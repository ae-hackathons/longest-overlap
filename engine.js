// Letters stand for symbols. Each block gets one fresh code unit.
function build(k, r) {
  if (!(Number.isInteger(k) && k>=8 && Number.isInteger(r) && r>0 && r<=64)) throw RangeError();
  const m=Math.floor(k/4)-1, z="A".repeat(k%4), j="B".repeat(m);
  const a="A"+j, R=a+j, H=z+R+"C"+R, blocks=[];
  const symbols="XYZDEFGHIJKLMNOPQRSTUVW0123456789abcdefghijklmnopqrstuvwxyz!@$%&";
  for(let i=0;i<r;i++){
    const x=symbols[i], Q=x+z+R, P=x+H;
    const left=j.slice(1)+P+Q+"C"+a, right=j+j+Q+Q+x;
    blocks.push({left,right,x,good:Q+P,bad:left+right.slice(m)});
  }
  const best=H+blocks.map(b=>b.good).join(""), worst=blocks.map(b=>b.bad).join("");
  const windows=w=>Array.from({length:w.length-k+1},(_,i)=>w.slice(i,i+k));
  const input=windows(best), N=blocks[0].good.length;
  return {k,r,m,H,blocks,best,worst,input,N,windows};
}
function overlap(a,b){
  for(let n=Math.min(a.length,b.length);n>0;n--)
    if(a.endsWith(b.slice(0,n)))return n;
  return 0;
}
// Both traces fold adjacent windows from right to left as in phase_single.
function trace(model,optimal=false){
  const {k,blocks,best,windows,m}=model,steps=[];
  function join(a,b,n,phase){
    const result=a+b.slice(n);
    steps.push({a,b,n,result,phase});
    return result;
  }
  function stitch(s){
    return windows(s).reduceRight((b,a)=>join(a,b,k-1,optimal?"optimal":"cycles"));
  }
  if(optimal)stitch(best);
  else{
    const pairs=blocks.map(b=>[stitch(b.left),stitch(b.right)]);
    const complete=pairs.map(([a,b])=>join(a,b,m,"pair"));
    complete.reduce((a,b)=>join(a,b,0,"finish"));
  }
  return steps;
}
// Count all ordered pairs, updating just those involving changed words.
function audit(model,steps,expected){
  const live=new Set(model.input), counts=[];
  const check=(v,msg)=>{if(!v)throw Error(msg)};
  check(live.size===model.input.length,"Duplicates");
  check(live.size===model.best.length-model.k+1,"Counting bound");
  function update(w,delta){
    for(const other of live)if(other!==w){
      for(const n of [overlap(w,other),overlap(other,w)])counts[n]=(counts[n]||0)+delta;
    }
  }
  const start=[...live];live.clear();
  for(const w of start){update(w,1);live.add(w)}
  const stats=[];
  for(const {a,b,n,result} of steps){
    check(a!==b&&live.has(a)&&live.has(b),"Missing input");
    const max=counts.findLastIndex(c=>c>0);
    check(n===max&&overlap(a,b)===n,"Nonmaximum overlap");
    check(result===a+b.slice(n),"Wrong join");
    stats.push({max,ties:counts[max],live:live.size});
    for(const w of [a,b]){live.delete(w);update(w,-1)}
    for(const w of live)check(!result.includes(w)&&!w.includes(result),"Contained string");
    update(result,1);live.add(result);
  }
  check(live.size===1&&live.has(expected),"Wrong final string");
  check(start.every(x=>expected.includes(x)),"Missing substring");
  return stats;
}
if(typeof module!=="undefined")module.exports={build,trace,audit,overlap};

// ExampleStar.lean uses the alphabet B=0, C=1, D=2, H=3.
function sharedExample() {
  const host = "DCBCHCBCDCBCHCB", four = "BCDCBCDCBCD", six = "DCBCHCDCBCHCD";
  const best = "CBCDCBCDCBCHCDCBCHCBCDCBC";
  const windows = w => Array.from({length:w.length-7}, (_,i)=>w.slice(i,i+8));
  const input = [host,four,six].flatMap(windows);
  const model = {k:8,best,input,windows};
  const steps = [];
  function merge(a,b,n) {
    const result = a+b.slice(n);
    steps.push({a,b,n,result});
    return result;
  }
  for (const w of [host,four,six]) windows(w).reduceRight((b,a)=>merge(a,b,7));
  const worst = merge(merge(four,host,1),six,0);
  const longStats = audit(model,steps,worst);
  const shortStats = audit(model,trace(model,true),best);
  return {...model,host,four,six,worst,steps,longStats,shortStats};
}
if(typeof module!=="undefined")module.exports.sharedExample=sharedExample;

// Enumerate orders of the original words. These need not be Greedy runs.
function pairOrders(){
  const inputs=["ABCDABCD","CDABCDAB","EFGHEFGH","GHEFGHEF"];
  function paths(left) {
    return left.length ? left.flatMap((x,i)=>paths(left.filter((_,j)=>i!==j)).map(rest=>[x,...rest])) : [[]];
  }
  return paths(inputs).map(words=>{
    const matches=words.slice(1).map((y,i)=>overlap(words[i],y));
    const text=words.reduce((s,w,i)=>s+w.slice(i?matches[i-1]:0),"");
    return {words,matches,text};
  });
}
if(typeof module!=="undefined") module.exports.pairOrders=pairOrders;
