// Exact finite-field and necessary-relaxation checks; no geometry existence assertion.
function audit(){
 const assert=(v)=>{if(!v)throw Error("assertion failed")},dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0)%3;
 const ranks=[];
 for(let r=3;r<=4;r++){
  const n=9-r,R=[];for(let x=0;x<3**n;x++){const v=Array.from({length:n},(_,i)=>Math.floor(x/3**i)%3);if(dot(v,v)===2)R.push(v)}
  let count=0,zero=0,patterns={};
  function rec(rows){if(rows.length===r){const C=Array.from({length:9},(_,j)=>rows.map((v,i)=>j<r?+(i===j):v[j-r]));if(C.some(v=>v.every(x=>!x))){zero++;return}
   const M={};for(const v of C){const f=v.find(x=>x);const k=v.map(x=>x*f%3).join("");M[k]=(M[k]||0)+1}
   const p=Object.values(M).sort((a,b)=>a-b).join(",");patterns[p]=(patterns[p]||0)+1;count++;return}
   for(const v of R)if(rows.every(u=>dot(u,v)===0))rec([...rows,v]);
  }rec([]);ranks.push({r,rows:R.length,count,zero,patterns});
 }
 assert(ranks[0].count===397440&&ranks[0].zero===146880&&ranks[1].count===46080&&ranks[1].zero===5760);
 const pats={0:[""],3:["3"],6:["3,3","6"],9:["1,1,1,1,1,1,1,1,1","1,1,1,2,2,2","3,3,3","3,6","9"]};
 assert(Object.keys(ranks[0].patterns).sort().join(";")==="1,1,1,1,1,1,1,1,1;1,1,1,2,2,2;3,3,3");
 assert(Object.keys(ranks[1].patterns).join(";")===pats[9][0]);
 const fit=(F,x,y,z)=>F>9||pats[F].some(s=>{const p=s?s.split(",").map(Number):[];return z?p.filter(v=>v===2).length>=x&&p.filter(v=>v===1).length>=y:p.filter(v=>v>=2).length>=x&&p.length>=x+y});
 function joint(Fs,Ft,x,y,z,w,E,a){
  if(Fs>9&&Ft>9)return true;
  if(!fit(Fs,x,y,a===9)||!fit(Ft,z,w,false))return false;
  if(Fs>9||Ft>9)return true; // conservative: no constraints on the larger multiset
  const S=Array(x).fill(2).concat(Array(y).fill(1)),T=Array(z).fill(2).concat(Array(w).fill(1)),g=S.map(v=>[v,0]).concat(T.map(v=>[0,v]),Array(E).fill([0,0])),sa=[],ta=[];
  function rec(i,left){if(i===g.length){if(left)return false;return pats[Fs].includes(sa.filter(Boolean).sort((a,b)=>a-b).join(","))&&pats[Ft].includes(ta.filter(Boolean).sort((a,b)=>a-b).join(","))}
   const [s,t]=g[i];for(let e=0;e<=left;e++){if(a===9&&s&&e)break;sa[i]=s+e;ta[i]=t+e;if(rec(i+1,left-e))return true}return false;
  }return rec(0,E);
 }
 let prior=0,after=0,ps=0,as=0,summary={},excluded=[];
 for(const a of [9,10])for(let q=81;q<=Math.min(87,9*a);q++)for(let ns=0;ns<=39;ns++)for(let nt=0;nt<=39;nt++){
  const U=120-q-ns-nt,Ds=3*ns-12*a+q,Dt=3*nt-12*(21-a)+q,e=87-q;
  if(U<0||Ds<0||Dt<0||Ds>2*ns||Dt>2*nt)continue;
  const Fs=Ds+e,Ft=Dt+e;let old=false,ok=false;
  for(let s1=0;s1<=ns;s1++){const s2=Ds-2*s1;if(s2<0||s1+s2>ns)continue;
   for(let t1=0;t1<=nt;t1++){const t2=Dt-2*t1;if(t2<0||t1+t2>nt)continue;
    const smallS=Fs<=6,smallT=Ft<=6;
    if(smallS&&smallT&&(Ds||Dt))continue;
    if(smallS&&(s1+2*s2>e||(a===9&&Ds)))continue;
    if(smallT&&t1+2*t2>e)continue;
    old=true;ps++;if(joint(Fs,Ft,s1,s2,t1,t2,e,a)){ok=true;as++}
   }
  }
  const key=a+"/"+q;summary[key]??=[0,0];if(old){prior++;summary[key][0]++}if(ok){after++;summary[key][1]++}else if(old)excluded.push({a,q,ns,nt,U,Fs,Ft});
 }
 assert(prior===293&&after===285&&ps===5590&&as===5389);
 return {ranks,prior,after,splitProfilesBefore:ps,splitProfilesAfter:as,summary,excluded};
}
console.log(JSON.stringify(audit(),null,2));
