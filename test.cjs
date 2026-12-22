const assert=require('node:assert/strict'), {build,trace,audit,overlap}=require('./engine.js');
for(const [k,r] of [[8,14],[8,15],[9,17],[11,21],[12,12],[8,32],[9,32]]){
  const model=build(k,r),s=trace(model);
  const stats=audit(model,s,model.worst);
  audit(model,trace(model,true),model.best);
  assert.equal(stats.length,model.input.length-1);
  assert.equal(model.worst.length-2*model.best.length,model.m*r-2*(k-1));
  if(k===8&&r===15){
    assert.deepEqual([model.input.length,model.best.length,model.worst.length],[180,187,375]);
    assert.throws(()=>audit(model,[{...s[0],n:0}],model.worst),/Nonmaximum/);
    assert.throws(()=>audit(model,[{...s[0],result:"X"}],model.worst),/Wrong join/);
  }
  console.log({k,r,inputs:model.input.length,best:model.best.length,long:model.worst.length,steps:s.length});
}
for(let k=8;k<=110;k++){
  const m=build(k,3);
  const words=m.blocks.flatMap(b=>[b.left,b.right]);
  assert.deepEqual(words.flatMap(m.windows).sort(),m.input.slice().sort());
  assert.equal(new Set(m.input).size,m.input.length);
  for(const a of words)for(const b of words)if(a!==b)assert(overlap(a,b)<=m.m);
  for(const b of m.blocks)assert.equal(overlap(b.left,b.right),m.m);
  assert.equal(m.N,2*k-2*m.m-2);
}
console.log("Two complete traces per instance, negative controls and structural checks through k=110 passed.");
const shared=require('./engine.js').sharedExample();
assert.deepEqual([shared.input.length,shared.best.length,shared.worst.length],[18,25,38]);
assert.deepEqual(shared.longStats.map(x=>x.max),[...Array(15).fill(7),1,0]);
assert.equal(shared.shortStats.length,17);
for(const [word,offset,start] of [[shared.four,3,5],[shared.six,5,7]]){
  assert.equal(word.slice(offset,offset+7),shared.host.slice(start,start+7));
}
assert(12*shared.worst.length>25*shared.input.length && 12*shared.worst.length<25*shared.best.length);
console.log("Shared host: 18 windows, 17 legal joins on each route, shortest 25, greedy example 38.");
const orders=require('./engine.js').pairOrders();
assert.equal(new Set(orders.map(o=>o.words.join())).size,24);
for (const {words,matches,text} of orders) {
  assert(words.every(w=>text.includes(w)));
  assert.equal(text.length+matches.reduce((s,m)=>s+m,0),32);
}
for (const n of [20,26,32]) assert.equal(orders.filter(o=>o.text.length===n).length,8);
console.log("All 24 path orders checked. Eight orders at each of 20, 26 and 32 letters.");
