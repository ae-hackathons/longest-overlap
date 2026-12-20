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
