// Exact necessary profile regression. Not a geometry existence test.
function audit(){
 const key=a=>a.filter(Boolean).sort((a,b)=>a-b).join(",");
 const P={0:[""],3:["3"],6:["3,3","6"],9:["1,1,1,1,1,1,1,1,1","1,1,1,2,2,2","3,3,3","3,6","9"]};
 const p12=new Set(["3,3,3,3","3,3,6","3,9","6,6","12"]);
 for(const s of P[9]){const a=s.split(",").map(Number);if(a.every(x=>x%3===0))continue;p12.add(key([...a,3]));for(let i=0;i<a.length;i++){let c=[...a];c[i]+=3;p12.add(key(c))}}
 for(let x=0;x<=4;x++)p12.add(key([...Array(x).fill(2),...Array(12-2*x).fill(1)]));P[12]=[...p12].sort();
 const fit=(F,x,y,z)=>F>12||P[F].some(s=>{const p=s?s.split(",").map(Number):[];return z?p.filter(v=>v===2).length>=x&&p.filter(v=>v===1).length>=y:p.filter(v=>v>=2).length>=x&&p.length>=x+y});
 function reducedOne(d,s){
  const N=2*d+s,n=d+s;
  if(N%3!==0)return false;
  if(N<=12&&!P[N].includes(key([...Array(d).fill(2),...Array(s).fill(1)])))return false;
  if(n===0)return true;
  for(let r=3;r<=5&&2*r<=n;r++){
   if(n>(3**r-1)/2)continue;
   if(n===2*r&&(d-r)%2!==0)continue;
   if(r===3){
    const n6=(N*N-9*N+6*d)/18,n3=(4*N-6*n6)/3,n0=13-n3-n6;
    if(![n0,n3,n6].every(v=>Number.isInteger(v)&&v>=0))continue;
   }
   return true;
  }
  return false;
 }
 const reducedOK=(d,s)=>reducedOne(d,s)&&reducedOne(s,d);
 function joint(Fs,Ft,x,y,z,w,E,a,strong){
  if(!fit(Fs,x,y,a===9)||!fit(Ft,z,w,false))return false;
  if(!strong&&(Fs>12||Ft>12))return true;
  const g=Array(x).fill([2,0]).concat(Array(y).fill([1,0]),Array(z).fill([0,2]),Array(w).fill([0,1]),Array(E).fill([0,0])),sa=[],ta=[];
  const good=(arr,F)=> (F>12||P[F].includes(key(arr)))&&(!strong||reducedOK(arr.filter(v=>v%3===2).length,arr.filter(v=>v%3===1).length));
  function rec(i,left,prev){if(i===g.length)return !left&&good(sa,Fs)&&good(ta,Ft);
   const [s,t]=g[i];let max=left;
   if(i&&g[i-1][0]===s&&g[i-1][1]===t)max=Math.min(max,prev);
   if(a===9&&s)max=0;
   for(let e=0;e<=max;e++){sa[i]=s+e;ta[i]=t+e;if(rec(i+1,left-e,e))return true}return false;
  }return rec(0,E,E);
 }
 let prior=0,after=0,ps=0,as=0,signed=0,summary={},excluded=[];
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
    if(!joint(Fs,Ft,x,y,z,w,E,a,false))continue;
    old=true;ps++;
    if(!reducedOK(x+w,y+z))continue;
    signed++;
    if(joint(Fs,Ft,x,y,z,w,E,a,true)){ok=true;as++}
   }
  }
  const k=a+"/"+q;summary[k]??=[0,0];if(old){prior++;summary[k][0]++}if(ok){after++;summary[k][1]++}else if(old)excluded.push({a,q,ns,nt,U,Fs,Ft});
 }
 if(prior!==281||ps!==5279)throw Error("baseline mismatch");
 return {prior,after,ps,signed,as,summary,excluded};
}
console.log(JSON.stringify(audit(),null,2));
