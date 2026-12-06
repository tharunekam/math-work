// Deterministic finite sanity checks for QuotientRemainderVariation.md.
let seed=412026;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
function b3(a){
  let s=new Set();
  for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
    let t=a[i]+a[j]+a[k];if(s.has(t))return false;s.add(t);
  }
  return true;
}
const base=[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074];
let rows=[base];
for(let k=0;k<25;k++){
  let a=[0];while(a.length<13){
    let v=a.at(-1)+1+rand(9);while(!b3([...a,v]))v++;a.push(v);
  }
  rows.push(a);
}
let cases=0,labels=0,coverChecks=0,cellChecks=0;
for(let a of rows){
  if(!b3(a))throw Error("not B3");
  for(let split=1;split<Math.min(6,a.length-2);split++){
    let P=a.slice(0,split),F=a.slice(split),H=P.at(-1);
    for(let q of [3,11,31,101,Math.max(1,Math.floor(a.at(-1)**(2/3)))])
      for(let K=1;K<=Math.min(4,F.length-1);K++){
        let edges=[];
        for(let k=0;k<K;k++){
          let C=F.filter((_,i)=>i%K===k);
          for(let j=1;j<C.length;j++){
            let x=C[j-1],y=C[j];
            edges.push({x,y,t:Math.floor(y/q)-Math.floor(x/q),v:y%q-x%q});
          }
        }
        let E=F.length-K,Z=Math.floor(F.at(-1)/q)-Math.floor(F[0]/q);
        let h=Math.ceil(4*K*(Z+1)/E);
        if(edges.length!==E||edges.reduce((s,e)=>s+e.t,0)>K*Z||4*edges.filter(e=>e.t>=h).length>E)throw Error("chain");
        for(let W of [0,1,7,Math.max(1,H),q]){
          let G=edges.filter(e=>e.t<h&&Math.abs(e.v)<=W);
          let set=new Set();
          for(let e of G)for(let p of P){
            let v=e.y-e.x+p;
            if(set.has(v))throw Error("duplicate");set.add(v);
            if(v<q*e.t-W||v>q*e.t+W+H)throw Error("range");
            labels++;
          }
          if(G.length*P.length>h*(2*W+H+1))throw Error("packing");
          if(4*h*(2*W+H+1)<E*P.length&&2*edges.filter(e=>Math.abs(e.v)>W).length<E)throw Error("variation");
          coverChecks++;
          let counts=new Map();
          for(let e of edges){
            let key=e.t+":"+Math.floor(e.v/(W+1));counts.set(key,(counts.get(key)||0)+1);
          }
          for(let v of counts.values()){
            if(v*P.length>W+H+1)throw Error("cell");cellChecks++;
          }
        }
        cases++;
      }
  }
}
console.log(JSON.stringify({rows:rows.length,cases,labels,coverChecks,cellChecks}));
