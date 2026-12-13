// Exact necessary pattern relaxation; not an existence test.
function audit(){
 const assert=v=>{if(!v)throw Error("assertion failed")};
 const key=a=>a.filter(Boolean).sort((a,b)=>a-b).join(",");
 const P={0:[""],3:["3"],6:["3,3","6"],9:["1,1,1,1,1,1,1,1,1","1,1,1,2,2,2","3,3,3","3,6","9"]};
 const p12=new Set(["3,3,3,3","3,3,6","3,9","6,6","12"]);
 for(const s of P[9]){const a=s.split(",").map(Number);if(a.every(x=>x%3===0))continue;p12.add(key([...a,3]));for(let i=0;i<a.length;i++){let c=[...a];c[i]+=3;p12.add(key(c))}}
 for(let x=0;x<=4;x++)p12.add(key([...Array(x).fill(2),...Array(12-2*x).fill(1)]));
 P[12]=[...p12].sort();
 // All reduced length-twelve profiles in PG(2,3).
 const pts=[];for(let x=1;x<27;x++){let v=[x%3,Math.floor(x/3)%3,Math.floor(x/9)];if(v.find(t=>t)===1)pts.push(v)}
 const outside=pts.map(h=>pts.map(v=>v.reduce((s,x,j)=>s+x*h[j],0)%3!==0));
 let rank3Checked=0,rank3Hits={};for(let n=0;n<3**13;n++){let a=Array.from({length:13},(_,j)=>Math.floor(n/3**j)%3);if(a.reduce((s,x)=>s+x,0)!==12)continue;rank3Checked++;if(outside.every(h=>a.reduce((s,w,i)=>s+(h[i]?w:0),0)%3===0)){let x=a.filter(t=>t===2).length;rank3Hits[x]=(rank3Hits[x]||0)+1}}
 assert(rank3Checked===201643&&rank3Hits[3]===234&&Object.keys(rank3Hits).length===1);
 const fit=(F,x,y,z,M)=>F>M||P[F].some(s=>{const p=s?s.split(",").map(Number):[];return z?p.filter(v=>v===2).length>=x&&p.filter(v=>v===1).length>=y:p.filter(v=>v>=2).length>=x&&p.length>=x+y});
 function joint(Fs,Ft,x,y,z,w,E,a,M){
  if(!fit(Fs,x,y,a===9,M)||!fit(Ft,z,w,false,M))return false;
  if(Fs>M||Ft>M)return true;
  const g=Array(x).fill([2,0]).concat(Array(y).fill([1,0]),Array(z).fill([0,2]),Array(w).fill([0,1]),Array(E).fill([0,0])),sa=[],ta=[];
  function rec(i,left){if(i===g.length)return !left&&P[Fs].includes(key(sa))&&P[Ft].includes(key(ta));
   const [s,t]=g[i];for(let e=0;e<=left;e++){if(a===9&&s&&e)break;sa[i]=s+e;ta[i]=t+e;if(rec(i+1,left-e))return true}return false;
  }return rec(0,E);
 }
 let prior=0,after=0,ps=0,as=0,summary={},excluded=[];
 for(const a of [9,10])for(let q=81;q<=Math.min(87,9*a);q++)for(let ns=0;ns<=39;ns++)for(let nt=0;nt<=39;nt++){
  const U=120-q-ns-nt,Ds=3*ns-12*a+q,Dt=3*nt-12*(21-a)+q,E=87-q;
  if(U<0||Ds<0||Dt<0||Ds>2*ns||Dt>2*nt)continue;
  const Fs=Ds+E,Ft=Dt+E;let old=false,ok=false;
  for(let x=0;x<=ns;x++){const y=Ds-2*x;if(y<0||x+y>ns)continue;
   for(let z=0;z<=nt;z++){const w=Dt-2*z;if(w<0||z+w>nt)continue;
    const smallS=Fs<=6,smallT=Ft<=6;
    if(smallS&&smallT&&(Ds||Dt))continue;
    if(smallS&&(x+2*y>E||(a===9&&Ds)))continue;
    if(smallT&&z+2*w>E)continue;
    if(!joint(Fs,Ft,x,y,z,w,E,a,9))continue;
    old=true;ps++;if(joint(Fs,Ft,x,y,z,w,E,a,12)){ok=true;as++}
   }
  }
  const k=a+"/"+q;summary[k]??=[0,0];if(old){prior++;summary[k][0]++}if(ok){after++;summary[k][1]++}else if(old)excluded.push({a,q,ns,nt,U,Fs,Ft});
 }
 assert(prior===285&&ps===5389&&after===281&&as===5279);
 return {massTwelveNecessaryPatterns:P[12],rank3Checked,rank3Hits,prior,after,splitProfilesBefore:ps,splitProfilesAfter:as,summary,excluded};
}
console.log(JSON.stringify(audit(),null,2));
