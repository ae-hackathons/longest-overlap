"use strict";
const el=id=>document.getElementById(id), put=(id,t)=>el(id).textContent=t;
let model,steps,stats;
const descriptions={
  cycles:"Following the windows around a loop saves every letter except one. Several pairs can tie for that saving.",
  optimal:"Taking consecutive windows along the shortest text adds one letter per merge.",
  pair:"The loops are closed. Greedy can join two from the same block because no pair has a longer match.",
  finish:"Every finished block ends with its own private letter. No other block contains it, so the best overlap is zero."
};
function display(){
  const j=Number(el("step").value)-1;
  const {a,b,n,result,phase}=steps[j], {ties,live}=stats[j];
  put("num",(j+1)+" / "+steps.length);
  el("prev").disabled=j===0; el("next").disabled=j===steps.length-1;
  const panel=el("match");panel.replaceChildren();
  const row=(label,s,start)=>{
    const title=document.createElement("small"), code=document.createElement("code");
    title.textContent=label+"  ("+s.length+")";
    const match=document.createElement("mark");match.textContent=s.slice(start,start+n);
    code.append(s.slice(0,start),match,s.slice(start+n));
    panel.append(title,code);
  };
  row("First string",a,a.length-n);row("Second string",b,0);row("Merged",result,a.length-n);
  put("comment","The best overlap is "+n+" letter"+(n===1?"":"s")+". "+ties+" ordered "+(ties===1?"pair reaches":"pairs reach")+" it among "+live+" strings. "+descriptions[phase]);
}
function go(i){el("step").value=i;display()}
function run(){
  const optimal=el("mode").value==="short";
  steps=trace(model,optimal);stats=audit(model,steps,optimal?model.best:model.worst);
  el("step").max=steps.length;
  el("pair").disabled=optimal;
  put("check","✓ All "+steps.length+" merges use a maximum overlap. The output contains all "+model.input.length+" inputs.");
  go(1);
}
function rebuild(){
  const k=+el("k").value,r=+el("r").value;model=build(k,r);
  const a=model.best.length,b=model.worst.length,d=b-2*a;
  put("rc",r);put("case",model.input.length+" distinct strings of "+k+" letters each. Each block adds "+model.N+" inputs.");
  put("upperLabel",k===8?"Longest":"Long run");
  put("extent",k===8?"Lean proves these are the shortest and longest possible runs on this input.":"The long run shows what is possible. We have not proved it is the longest for this input length.");
  put("olen",a);put("blen",b);
  const scale=Math.max(b,2*a);
  el("opt").style.width=(100*a/scale)+"%";el("bad").style.width=(100*b/scale)+"%";
  put("gap",(b/a).toFixed(4)+"× the minimum. "+(d===0?"Exactly twice as long.":Math.abs(d)+" character"+(Math.abs(d)===1?"":"s")+(d>0?" above":" below")+" twice the minimum."));
  const data=el("data");data.replaceChildren();
  for(const [name,s] of [["Inputs",model.input.join("  ")],["Shortest run",model.best],["Long run",model.worst]]){
    const code=document.createElement("code");code.textContent=s;data.append(name,code)
  }
  run();
}
function threshold(){const k=+el("k").value;el("r").value=Math.floor(2*(k-1)/(Math.floor(k/4)-1))+1;rebuild()}
el("k").onchange=el("first").onclick=threshold;
el("r").oninput=rebuild;el("mode").onchange=run;
el("pair").onclick=()=>go(1+steps.findIndex(s=>s.phase==="pair"));
el("step").oninput=display;el("end").onclick=()=>go(steps.length);
el("prev").onclick=()=>go(+el("step").value-1);
el("next").onclick=()=>go(+el("step").value+1);
el("download").onclick=()=>{
  const blob=new Blob([JSON.stringify({model,short:trace(model,true),long:trace(model)},null,2)],{type:"application/json"});
  const link=document.createElement("a");link.href=URL.createObjectURL(blob);link.download="overlap-"+model.k+"-"+model.r+".json";
  link.click();setTimeout(()=>URL.revokeObjectURL(link.href),1000);
};
rebuild();

const example=sharedExample();
function selectContact(shorter) {
  const name=shorter?"four":"six", piece=example[name], offset=shorter?3:5;
  const vertex=piece.slice(offset,offset+7), at=example.host.indexOf(vertex);
  for (const key of ["four","six"]) el(key).setAttribute("aria-pressed",key===name);
  function highlight(key,s,i) {
    const mark=document.createElement("mark");
    mark.textContent=s.slice(i,i+7);
    el(key).replaceChildren(s.slice(0,i),mark,s.slice(i+7));
  }
  highlight("host",example.host,at);
  highlight("leaf",piece,offset);
  put("which",shorter?"Four-step loop":"Six-step loop");
  put("site","They share "+vertex+", starting at letter "+(at+1)+" of the host. A shared stretch inside a word can’t always be used at a join.");
}
function compareExample(useOpt) {
  el("inputs").setAttribute("aria-pressed",!useOpt);
  el("minimum").setAttribute("aria-pressed",useOpt);
  const g=example.worst.length,d=useOpt?example.best.length:example.input.length;
  put("fraction",g+" ÷ "+d+" ≈ "+(g/d).toFixed(4)+(12*g>25*d?" > ":" < ")+"25/12");
  put("lesson",useOpt?"This is the actual ratio. Any text containing 18 different eight-letter inputs needs at least 25 letters, and the shorter run achieves it.":"This shortcut overstates the ratio. It counts inputs and leaves out the seven extra letters even the shortest text needs.");
}
for (const name of ["four","six"]) el(name).onclick=()=>selectContact(name==="four");
for (const name of ["inputs","minimum"]) el(name).onclick=()=>compareExample(name==="minimum");
selectContact(true);
compareExample(true);
for (const [name,w] of [["Shortest",example.best],["Greedy example",example.worst]]) {
  const code=document.createElement("code");code.textContent=w;
  el("exampleOutputs").append(name+" ("+w.length+" letters)",code);
}
el("exampleOutputs").append("Both runs cover all 18 inputs. All 17 joins in each run use a longest available match. The longer run saves seven letters on each of its first 15 joins, then one and zero.");

{
  const orders=pairOrders();
  let index=0;
  const showOrder=i=>{
    index=(i+orders.length)%orders.length;
    const {words,matches,text}=orders[index];
    const lines=el("pathWords");
    lines.replaceChildren();
    let offset=0;
    for(const [j,w] of words.entries()){
      const match=j?matches[j-1]:0;
      const row=document.createElement("div");
      const mark=document.createElement("mark");
      mark.textContent=w.slice(0,match);
      row.append(" ".repeat(offset),mark,w.slice(match));
      lines.append(row);
      offset+=8-(matches[j]||0);
    }
    put("pathOutput",text);
    put("orderNum","Order "+(index+1)+" of "+orders.length);
    put("orderTotal","32 − ("+matches.join(" + ")+") = "+text.length+" letters");
    put("orderReason",text.length===20?"Both pairs stay together. Each saves six letters. This is one of the eight shortest orders.":text.length===26?"One pair stays together. Splitting the other pair costs six extra letters.":"The pairs alternate. No neighboring words match, so all 32 letters remain.");
    for (const id of ["groupPairs","splitPairs"]) el(id).setAttribute("aria-pressed",String(id==="groupPairs"?text.length===20:text.length===32));
  };
  el("pathPrev").onclick=()=>showOrder(index-1);
  el("pathNext").onclick=()=>showOrder(index+1);
  el("groupPairs").onclick=()=>showOrder(0);
  el("splitPairs").onclick=()=>showOrder(orders.findIndex(o=>o.text.length===32));
  showOrder(0);
}
