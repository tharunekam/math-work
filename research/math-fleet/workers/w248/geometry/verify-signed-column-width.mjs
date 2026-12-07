import assert from "node:assert/strict";
function audit(p) {
  const mod=v=>(v%p+p)%p;
  const inv=Array.from({length:p},(_,v)=>{for(let a=1;a<p;a++)if(a*v%p===1)return a;return 0;});
  const encode=v=>v.reduce((a,b)=>p*a+mod(b),0);
  const list=[[1,0,0,1]],ids=new Map([[encode(list[0]),0]]),edges=[],values=[],poles=[];
  for(let i=0;i<list.length;i++) {
    const [a,b,c,d]=list[i];values.push(d?b*inv[d]%p:p);poles.push(c?a*inv[c]%p:p);
    const v=[[a,a+b,c,c+d],[a,b-a,c,d-c],[b,-a,d,-c]].map(m=>m.map(mod));
    edges.push(v.map(w=>{const key=encode(w);if(!ids.has(key)){ids.set(key,list.length);list.push(w);}return ids.get(key);}));
  }
  assert.equal(list.length,p*(p*p-1));let trials=0,state=7;
  function rnd(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state;}
  for(let k=1;k<=Math.min(7,p+1);k++)for(let test=0;test<30;test++){
    const A=new Set();
    while(A.size<k)A.add((rnd()>>>8)%(p+1));
    const U=new Set();for(let i=0;i<list.length;i++)if(A.has(values[i])&&(test%5===0||rnd()%11<=test%11))U.add(i);
    const outside=new Set(),T1=new Set(),T2=new Set();let s=0,q=0;
    for(const i of U){const second=A.has(poles[i]);if(second)q++;else s++;
      for(const [j,z] of edges[i].entries())if(!U.has(z)){outside.add(z);if(j<2)(second?T2:T1).add(z);}
    }
    const m=U.size,K=k*(k-1)*(k-2),J=k*(k-1)*(p-1);
    assert(T1.size>=s-4*K&&T2.size>=2*q-6*K);
    assert(outside.size>=T1.size+Math.max(s,T2.size));
    assert(3*outside.size>=4*m-24*K&&outside.size>=3*m-6*J);
    trials++;
  }
  return {p,order:list.length,trials};
}
for(const p of [5,7,11,13,17,19,23,29,31])console.log(JSON.stringify(audit(p)));
