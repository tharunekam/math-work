
function controls(){
 const choose2=n=>n*(n-1)/2;
 function build(groups){
  const n=groups.length,d=Array(n).fill(0),h=Array(n).fill(0),p=Array(n).fill(0),b=Array(n).fill(0),R=Array(n).fill(0),co=Array.from({length:n},()=>Array(n).fill(0)),hp=co.map(x=>x.slice());
  const ordinary=new Set;let E=0,H=0,A=0;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)if((groups[i]+1)%3===groups[j]){R[i]|=1<<j;d[i]++;A++;}else if(i!==j&&groups[i]===groups[j])b[i]++;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
   const vs=[i,j,k],g=vs.map(v=>groups[v]),ts=(1<<i)|(1<<j)|(1<<k),D=new Set(g);
   const e=D.size===3||g.some((v,ix)=>g[(ix+1)%3]===v&&g[(ix+2)%3]===(v+1)%3);
   const f=vs.filter(v=>(R[v]&(ts^(1<<v)))===(ts^(1<<v))).length;
   if(f>1||(e&&f))throw Error('invalid positive control');
   if(e){ordinary.add(ts);E++;}else if(!f)H++;
   vs.forEach(v=>{p[v]+=Number(e);h[v]+=Number(!e&&!f);});for(const v of vs)for(const w of vs)if(v!==w){co[v][w]+=Number(e);hp[v][w]+=Number(!e&&!f);}
  }
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let l=0;l<k;l++){const a=[i,j,k,l],mask=a.reduce((m,v)=>m|(1<<v),0);if(a.every(v=>ordinary.has(mask^(1<<v))))throw Error('control tetrahedron');}
  if(E+H+d.reduce((a,x)=>a+choose2(x),0)!==n*(n-1)*(n-2)/6)throw Error('control accounting');
  return {A,E,H,R,d,h,p,b,co,hp};
 }
 const output=[];
 for(const masses of [[6,6,6],[5,6,7]]){
  const ids=masses.flatMap((s,i)=>Array(s).fill(i)),q=build(ids);let signed=0;
  for(let i=0;i<18;i++)for(let j=0;j<18;j++)if(i!==j){const next=ids.slice();next[j]=ids[i];let r=build(next);
   const xy=q.R[i]>>j&1,yx=q.R[j]>>i&1,de=q.p[i]-q.p[j]+q.d[i]-q.co[i][j]-xy,da=q.b[j]-q.b[i]-xy-yx;
   const df=(q.p[i]-q.h[i])-(q.p[j]-q.h[j])-(q.co[i][j]-q.hp[i][j])+q.d[i]-q.b[i]-(xy?1:yx?0:-1);
   if(r.E-q.E!==de||r.A-q.A!==da||r.E-r.H-q.E+q.H!==df)throw Error('clone control failed');
   signed++;
  }
  output.push({masses,E:q.E,A:q.A,H:q.H,replacementChecks:signed});
 }
 return output;
}

module.exports=controls;
