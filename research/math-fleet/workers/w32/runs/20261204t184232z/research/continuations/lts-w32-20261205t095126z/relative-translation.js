function search(A,B,g){
 const [a,b,c]=g,q=(x,y)=>a*x*x+2*b*x*y+c*y*y;
 const D=[...new Map(A.flatMap(([x,y])=>B.map(([u,v])=>[x-u,y-v])).map(p=>[p.join(","),p])).values()];
 const gcd=(x,y)=>{x=Math.abs(x);y=Math.abs(y);while(y)[x,y]=[y,x%y];return x};
 const norm=(x,y,z)=>{let d=gcd(gcd(x,y),z);if(!d)return [0,0,0];let s=z<0||z===0&&(x<0||x===0&&y<0)?-d:d;return [x/s,y/s,z/s]};
 const lines=new Map();
 for(let i=0;i<D.length;i++)for(let j=0;j<i;j++){
  const [x,y]=D[i],[u,v]=D[j];let X=2*(a*(x-u)+b*(y-v)),Y=2*(b*(x-u)+c*(y-v)),Z=q(u,v)-q(x,y);let d=gcd(gcd(X,Y),Z);if(X<0||X===0&&Y<0)d=-d;const l=[X/d,Y/d,Z/d];lines.set(l.join(","),l);
 }
 const L=[...lines.values()],seen=new Set();let best=null,valid=0;
 function test(X,Y,Z){const t=norm(X,Y,Z);if(t[2]===0)return;const key=t.join(",");if(seen.has(key))return;seen.add(key);const [u,v,w]=t;const S=new Set();for(const [x,y] of D){const xx=x*w+u,yy=y*w+v;if(xx===0&&yy===0)return;const d=q(xx,yy);if(!Number.isSafeInteger(d)||!Number.isSafeInteger(xx*xx)||!Number.isSafeInteger(yy*yy)||!Number.isSafeInteger(2*b*xx*yy))throw Error("integer range");S.add(d)}valid++;
  if(!best||S.size<best.count||S.size===best.count&&(w<best.t[2]||w===best.t[2]&&Math.abs(u)+Math.abs(v)<Math.abs(best.t[0])+Math.abs(best.t[1])))best={count:S.size,t};
 }
 for(let i=0;i<L.length;i++){
  const [x,y,z]=L[i];let h=x*x+y*y;
  // The line has infinitely many points; D.length+1 different choices suffice.
  for(let k=0;k<=D.length;k++){let u=z*x+k*y*h,v=z*y-k*x*h;if(!D.some(([dx,dy])=>dx*h+u===0&&dy*h+v===0)){test(u,v,h);break}}
  for(let j=0;j<i;j++){const [u,v,w]=L[j];let d=x*v-y*u;if(d)test(z*v-y*w,x*w-z*u,d)}
 }
 let m=1+Math.max(...D.map(([x,y])=>Math.max(Math.abs(x),Math.abs(y))));test(m,0,1);test(0,0,1);
 const hist={};for(const [x,y] of A)for(const [u,v] of B){const [X,Y,Z]=best.t;let d=q((x-u)*Z+X,(y-v)*Z+Y);hist[d]=(hist[d]||0)+1}
 return {A,B,g,differenceCount:D.length,lineCount:L.length,validCandidates:valid,...best,hist,denominator:best.t[2]**2};
}

function audit(result){
 const {A,B,g,count}=result,[a,b,c]=g.map(BigInt);
 const D=[];for(const p of A)for(const q of B){const v=[BigInt(p[0]-q[0]),BigInt(p[1]-q[1])];if(!D.some(w=>w[0]===v[0]&&w[1]===v[1]))D.push(v)}
 if(2*count>=D.length)throw Error("rank-one lower bound does not suffice for audit");
 const Q=(x,y)=>a*x*x+2n*b*x*y+c*y*y;
 // Work with center C=-t, directly solve raw bisectors without deduplication.
 const M=[];for(let i=0;i<D.length;i++)for(let j=i+1;j<D.length;j++){
  const [x,y]=D[i],[u,v]=D[j];M.push([2n*(a*(x-u)+b*(y-v)),2n*(b*(x-u)+c*(y-v)),Q(x,y)-Q(u,v)]);
 }
 let nonparallel=0,improving=0,equal=0;
 for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++){
  const [x,y,z]=M[i],[u,v,w]=M[j],h=x*v-y*u;if(h===0n)continue;nonparallel++;
  const X=z*v-y*w,Y=x*w-z*u;const values=new Set();let reject=false;
  for(const [dx,dy] of D){const xx=dx*h-X,yy=dy*h-Y;if(xx===0n&&yy===0n){reject=true;break}values.add(Q(xx,yy));if(values.size>count){reject=true;break}}
  if(!reject){if(values.size<count)improving++;else equal++}
 }
 if(improving||!equal)throw Error("audit disagrees");
 return {name:result.name,g:result.g,rawBisectors:M.length,nonparallel,equal,improving};
}

function templates(){
 const A=[[1,13],[1,15],[3,13],[12,2],[12,4],[10,4]],B=[[0,3],[13,14],[2,3],[2,5],[11,12],[11,14]];
 const H=[[0,0],[1,-2],[1,1],[2,-1],[2,2],[3,-3],[3,0],[4,-2],[4,1],[5,-4],[5,-1],[6,-3]],K=[[1,-1],[1,0],[2,-2],[2,0],[2,1],[3,-2],[3,-1],[3,1],[4,-3],[4,-1],[4,0],[5,-3]];
 const C=[[0,0],[-13,-9],[-11,-11],[-11,-9],[-11,-7],[-9,-9]],D=[[-21,-8],[-12,-19],[-12,1],[-10,1],[-1,-10],[-1,-8]];
 const E=[[1,-11],[0,12],[23,13],[-22,-12],[24,-10],[-23,11]],F=[[11,24],[-10,-23],[12,1],[-11,0],[13,-22],[-12,23]];
 const out=[["three-block",A,B],["anchored-six",C,D],["two-hit-six",E,F],["triangular-twelve",H,K]];
 for(const n of [4,6,8,10,12,16]){let pts=[];for(let i=-4;i<=4;i++)for(let j=-4;j<=4;j++)pts.push([i,j]);pts.sort((p,q)=>p[0]**2+p[1]**2-q[0]**2-q[1]**2||p[0]-q[0]||p[1]-q[1]);const P=pts.slice(0,n);out.push(["same-disk-"+n,P,P])}
 return out.flatMap(([name,A,B])=>[[1,0,1],[2,1,2],[1,0,2]].map(g=>({name,A,B,g})));
}

function mixedTemplates(){
 // Two radius groups in each color, constructed from separated Gaussian split factors.
 // Norms: A 5*41 and 13*101, B 5*101 and 13*41.
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
 const orb=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x],[x,-y],[y,x],[-x,y],[-y,-x]];
 const z=orb(mul([2,1],[5,4])),w=orb(mul([3,2],[10,1])),u=orb(mul([2,1],[10,-1])),v=orb(mul([3,2],[5,-4]));
 const out=[];
 for(let k=0;k<6;k++){
  const take=(P,offset,step)=>Array.from({length:3},(_,i)=>P[(offset+i*step)%8]);
  const A=[...take(z,k,1),...take(w,2*k%8,3)],B=[...take(u,(k+1)%8,3),...take(v,(3*k+2)%8,1)];
  out.push({name:"mixed-radii-"+k,A,B,g:[1,0,1]});
 }
 return out;
}
const results=[...templates(),...mixedTemplates()].map(({name,A,B,g})=>({name,...search(A,B,g)}));
const audits=results.filter(r=>['three-block','two-hit-six','triangular-twelve'].includes(r.name)&&r.g.join(',')==='1,0,1').map(audit);
console.log(JSON.stringify({results,audits},null,2));
