"use strict";
const fs=require("node:fs"),{DegreeReader}=require("./47-degree-replay.cjs"),h=require("./high_horizon.cjs");
const [src,met,output]=process.argv.slice(2),r=new DegreeReader(fs.readFileSync(src,"utf8"),JSON.parse(fs.readFileSync(met)));
const first={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},stack=[[first,null,first.X]],cases=[];
let zero=0,activePrice=0,activeDegree=0;
while(stack.length){const [st,par,native]=stack.pop(),[bit,at,idx,next]=r.position();
 const terminal=BigInt(st.D)>=2n*h.K(st);let tag=0;
 if(!terminal){tag=r.symbol();r.bit=bit;}
 const w=r.step(st,par);
 if(st.c===0&&!terminal&&(zero++%263)===131){
   let mode=0;if(idx===next){mode=r.sparse[at]%4;
     if(mode===3){let j=at+1,v=0,b,k=0;do{b=r.sparse[j++];v+=(b&127)*2**k;k+=7;}while(b>=128);const lim=2**st.X.length;if(v>=lim)mode=4+v-lim;}
   }
   const usePrice=mode!==3,leanMode=mode===1?3:mode,deg=tag>2?tag-2:0;
   const cs=new Map(st.X.map((x,i)=>[String(x),w.costs[i]])),prices=native.map(x=>cs.get(String(x)));
   cases.push("  ⟨"+[st.b,w.z,w.H,w.scale,deg,leanMode,usePrice,"["+native.join(",")+"]","["+prices.join(",")+"]"].join(",")+"⟩");
   if(usePrice)activePrice++;if(deg)activeDegree++;
 }
 for(let i=w.children.length-1;i>=0;i--){const ch=w.children[i],use=new Set(ch.X.map(String));stack.push([ch,w.z,st.c?ch.X:[ch.b,...native.filter(x=>String(x)!==String(ch.b)&&use.has(String(x))).reverse()]]);}
}
const head="import MathFleet.W114.CompactPrices\nimport MathFleet.W114.DegreeCutoff\n\n"+
"namespace MathFleet.W114.ProposalBench\nopen MathFleet.W114.ZeroThree MathFleet.W114.Stream47\n\n"+
"structure ActualRow where\n  b : ℕ\n  z : ℕ\n  H : ℕ\n  scale : ℕ\n  degree : ℕ\n  mode : ℕ\n  price : Bool\n  xs : List ℕ\n  costs : List ℕ\n\n"+
"set_option maxRecDepth 32768 in\nset_option maxHeartbeats 4000000 in\ndef inputs : List ActualRow := [\n";
const tail="]\n\ndef check (classify : ℕ → Bool) (leap : Bool) (r : ActualRow) : Bool :=\n  (!r.price || recoverPricesUsing classify leap r.xs r.z r.H r.scale r.mode == r.costs) &&\n  (r.degree==0 || cutoffAfterUsing classify leap r.b 0 r.H r.degree r.xs == r.z)\n\ndef audit (classify : ℕ → Bool) (leap : Bool) : Bool := inputs.all (check classify leap)\n\nend MathFleet.W114.ProposalBench\n";
fs.writeFileSync(output,head+cases.join(",\n")+tail);
console.log(JSON.stringify({zero_nonterminals:zero,cases:cases.length,price_calls:activePrice,degree_calls:activeDegree,seed:131,stride:263}));
