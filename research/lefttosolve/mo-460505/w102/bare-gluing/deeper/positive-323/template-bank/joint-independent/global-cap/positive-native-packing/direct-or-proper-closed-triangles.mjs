export function exhaustClosedTriangles(g, limit=1) {
 const {N,D,add,sub,rep}=g,known=[];for(let d=1;d<N;d++)if(rep[d]===d&&D[d]>=0)known.push(d);
 const touched=new Set(g.hosts.at(-1).cells.map(a=>a[0]));known.sort((a,b)=>(touched.has(b)-touched.has(a))||a-b);
 const seen=new Int32Array(N),lits=new Int16Array(28),witnesses=[];let serial=0,examined=0;
 for(const d of known)for(let b=1;b<N;b++){if(d===b||D[d]===add(d,b))continue;
   serial++;examined++;lits[0]=0;lits[1]=d;lits[2]=b;seen[0]=seen[d]=seen[b]=serial;
   let n=3,closed=true;const parents=[];
   for(let j=1;j<n&&n<28;j++)for(let i=0;i<j&&n<28;i++){
     const p=lits[i],q=lits[j],t=D[sub(p,q)];if(t<0){closed=false;continue;}
     const z=sub(t,add(p,q));if(seen[z]===serial)continue;
     seen[z]=serial;lits[n++]=z;parents.push([p,q,z]);
   }
   if(n===28||closed&&n<27){
     witnesses.push({noncollinear_seed:[0,d,b],signed_seed_check:[d,D[d],add(d,b)],reason:n===28?'28-point plane':'closed proper noncollinear subset',points:Array.from(lits.slice(0,n)),parents});
     if(witnesses.length>=limit)return {examined,witnesses,exhausted:false};
   }
 }
 return {examined,witnesses,exhausted:true};
}
