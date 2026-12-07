'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
function halfwordBounds(radius){
 const rows=[[0,1]],seen=new Set(rows.map(v=>v.join())),levels=[];let front=rows,maximum=1;
 for(let d=1;d<=radius;d++){
  const next=[];for(const [a,b] of front)for(let z of [[b,-a],[a,b+a],[a,b-a]]){
    if(z[0]<0||(!z[0]&&z[1]<0))z=[-z[0],-z[1]];
    const key=z.join();if(seen.has(key))continue;seen.add(key);next.push(z);maximum=Math.max(maximum,Math.abs(z[0]),Math.abs(z[1]));
  }front=next;levels.push([d,next.length,seen.size,maximum]);
 }return {radius,rows:seen.size,maximum,levels};
}

function mixedParts(m,table,fixed){
 const all=[];for(const s of [2,4]){let p=(m-s)/2;let nParts=0,def=0,lower=0;
 const unpaid=[];for(let j=0;2*j<=p;j++){function step(left,cap,parts,cost){
   if(left){for(let q=1;q<=Math.min(cap,left);q++)step(left-q,q,[...parts,q],cost+table[q][0]);return;}
   nParts++;if(cost>=2*m)return;def++;
   let cnt=new Map;for(let x of parts)cnt.set(x,1+(cnt.get(x)||0));let base=cost;
   for(const [q,t]of cnt)if(t%2)base+=2*((fixed[q]??table[q][0]/2)-table[q][0]/2);
   if(base>=2*m)return;lower++;
   let allFixed=cnt.size===parts.length,isolated=j===0&&s===2?4:0,lf=allFixed?2*s:0;
   if(base+isolated+lf<2*m)unpaid.push({j,parts,base,gap:2*m-base,allFixed,isolated,lf});
 }step(p-2*j,p,[],2*table[j][s/2]);}
 all.push({m,s,nParts,def,lower,unpaid});}return all;
}
function adjacentSplitTransfer(shape,j,cap){
 const canon=a=>a.find(x=>x)<0?a.map(t=>-t):a;
 const mul=([a,b,c,d],[e,f,g,h])=>canon([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);
 const I=[1,0,0,1],S=[0,-1,1,0],T=[1,1,0,1],V=[1,-1,0,1],marks=[I,S,T,V];
 const neigh=A=>new Map(A.flatMap(v=>marks.map(t=>{const y=mul(v,t);return[y.join(),y];})));
 const universe=[...neigh(shape).values()],index=new Map(universe.map((z,i)=>[z.join(),i]));
 const spheres=[[I]],seen=new Set([I.join()]);for(let r=1;r<=3;r++){
  const next=[];for(const x of spheres[r-1])for(const t of marks.slice(1)){
   const y=mul(x,t),k=y.join();if(!seen.has(k)){seen.add(k);next.push(y);}
  }spheres.push(next);
 }
 const two=spheres.slice(0,3).flat(),stats={closed:universe.length,adjacencies:0,markings:0,distance:0,affordable:0,exposed:0,min:null};
 for(let i=0;i<universe.length;i++)for(const e of [-1,1]){
  const u=universe[i],v=mul(u,[1,e,0,1]),h=index.get(v.join());if(h===undefined)continue;
  stats.adjacencies++;const all=universe.filter((_,z)=>z!==i&&z!==h),ru=mul(u,S).join(),rv=mul(v,S).join();
  const ray=d=>mul(u,[1,-e*d,0,1]).join();
  function choose(start,A){
   if(A.length!==j){for(let z=start;z<=all.length-j+A.length;z++)choose(z+1,[...A,all[z]]);return;}
   stats.markings++;if(A.some(x=>x.join()===ru||x.join()===rv))return;
   for(let d=0;d<=3;d++){const p=ray(d),forbid=spheres.slice(0,Math.min(4,2+d)).flat();
    if(A.some(x=>forbid.some(w=>mul(x,w).join()===p)))return;
   }
   stats.distance++;const N=neigh(A),R=neigh([...A,u,v]);
   const cost=N.size+R.size+Number(!N.has(ru))+Number(!N.has(rv))+Number(!N.has(v.join()));
   stats.min=stats.min===null?cost:Math.min(stats.min,cost);if(cost>cap)return;stats.affordable++;
   const shadow=new Set(A.flatMap(x=>two.map(w=>mul(x,w).join())));
   if(A.every(x=>spheres[3].some(w=>!shadow.has(mul(x,w).join()))))stats.exposed++;
  }choose(0,[]);
 }
 return stats;
}

function cuspDistances68(){
  // The inverse has bottom-right entry a. Thus a,c,d obey the row bound.
  const height=5000,side=2*height+1;
  function encode(c,d){
    if(Math.max(Math.abs(c),Math.abs(d))>=height)throw Error('row overflow');
    return (c<0||c===0&&d<0)?(-c+height)*side-d+height:(c+height)*side+d+height;
  }
  const decode=x=>[Math.floor(x/side)-height,x%side-height];
  let wave=[encode(0,1)],seen=new Set(wave),max=1;
  for(let r=1;r<=25;r++){
    const next=[];
    for(const x of wave){const [c,d]=decode(x);
      for(const y of [encode(d,-c),encode(c,c+d),encode(c,d-c)])
        if(!seen.has(y)){seen.add(y);next.push(y);}
    }
    wave=next;
  }
  for(const x of seen){let [c,d]=decode(x);max=Math.max(max,c,Math.abs(d));}
  if(max!==1549||seen.size!==242786)throw Error('radius-25 row count');
  const exceptions=new Map();let candidates=0;
  for(const x of seen){
    const [c,d]=decode(x);if(c<1340)continue;
    for(const n of [c-1,c+1]){
      if(n<1341)continue;
      const residue=(d%n+n)%n,k=Math.min(residue,n-residue);
      if(k<24||200*k>93*n)continue;
      for(const a0 of [d,-d,d+1,d-1,-d+1,-d-1])for(let t=Math.ceil((-max-a0)/n);a0+n*t<=max;t++){
        const a=a0+n*t;if((a*d-1)%c)continue;
        // The determinant fixes b; imposing a separate bound on b is unnecessary.
        candidates++;
        exceptions.set(n,Math.min(k,exceptions.get(n)??Infinity));
      }
    }
  }
  return {rows:seen.size,max,candidates,exceptional:[...exceptions].sort((a,b)=>a[0]-b[0])};
}


function verify(){
 const bottom=halfwordBounds(22);
 if(bottom.rows!==57314||bottom.maximum!==631)throw Error('halfword bound');
 const cusps=cuspDistances68();if(cusps.candidates!==0)throw Error('short crossing between cusps');
 const profile=fixedProfile(3,33,2).profile;
 const fixed=Object.fromEntries(profile.map((row,q)=>[q,q%2?2*Math.ceil(row[0]/4):row[0]/2]));
 const parts=mixedParts(68,profile,fixed);
 const expected=[[[8,[17],6],[16,[1],6]],[[0,[16,16],4],[8,[8,8],4],[10,[6,6],4],[16,[],12]]];
 if(JSON.stringify(parts.map(r=>r.unpaid.map(z=>[z.j,z.parts,z.gap])))!==JSON.stringify(expected))throw Error('unaccounted partition');
 const transfers=[];
 for(const [q,n,j,cap] of [[8,16,8,35],[6,12,10,43]]){
   const shapes=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
   if(shapes.length!==(q===8?2:1))throw Error('extremal shapes');
   const results=shapes.map(a=>adjacentSplitTransfer(a,j,cap));
   if(results.some(x=>x.affordable!==0))throw Error('double split transfers');
   transfers.push([q,n,j,cap,results]);
 }
 return {bottom,cusps,parts,transfers};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify,mixedParts,halfwordBounds,cuspDistances68,adjacentSplitTransfer};
