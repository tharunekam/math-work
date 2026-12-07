import {readFileSync} from 'node:fs';
const T=JSON.parse(readFileSync(new URL('./regular-limit-tetrahedra.json',import.meta.url),'utf8'));
function limitCheck(T){
 const sum=a=>a.reduce((s,z)=>s+z,0),sub=(x,y)=>x.map((a,i)=>a-y[i]),dot=(x,y)=>sum(x.map((a,i)=>a*y[i])),cross=(x,y)=>[x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),assert=(b,s)=>{if(!b)throw Error(s);};
 const edges=t=>t.flatMap((v,i)=>t.slice(0,i).map(w=>sub(v,w)));
 function separate(a,b){const dir=edges(a),eir=edges(b),axes=dir.flatMap(v=>dir.concat(eir).map(w=>cross(v,w))).concat(eir.flatMap(v=>eir.map(w=>cross(v,w))));
 return axes.some(n=>n.some(x=>x!==0)&&(Math.max(...a.map(v=>dot(v,n)))<=Math.min(...b.map(v=>dot(v,n)))||Math.max(...b.map(v=>dot(v,n)))<=Math.min(...a.map(v=>dot(v,n)))));}
 let vols=[];for(let k=0;k<2;k++){const tets=T[k],lo=k===0?6:0,hi=k===0?18:6;let total=0;for(const [j,P]of tets.entries()){assert(P.every(([x,y,z])=>0<=x&&x<=y&&y<=z&&z<=12&&lo<=x+y+z&&x+y+z<=hi),'tet inclusion');let vol=Math.abs(dot(sub(P[1],P[0]),cross(sub(P[2],P[0]),sub(P[3],P[0]))));assert(vol>0,'positive volume');total+=vol;assert(tets.slice(0,j).every(U=>separate(P,U)),'overlapping interiors');}assert(total===[828,36][k],'exact slab-volume cover');vols.push(total);}
 const cert=[];let zeros=0,smallest=Infinity;
 for(let mask=0;mask<64;mask++){const f=Array.from({length:6},(_,i)=>mask>>i&1),k=sum(f);if(k!==3&&k!==4)continue;for(let p=0;p<6;p++){if(f[p])continue;
  function value(z,d){const X=z.map(a=>2*a),D=2*d,Y=f.map(b=>b*D);Y[p]=9*d-sum(X)-k*D;const ext=sum(Y.map((v,i)=>v*(Y[(i+1)%6]+X[i%3])))-3*D*D/2;
   return [ext+X[0]*X[1],ext+D*X[0]+X[1]*X[2]-D*D/2];}
  for(const [ix,P] of T[k-3].entries()){let L=[0,1],U=[1,1],pairs=[];for(let i=0;i<4;i++)for(let j=0;j<=i;j++){const a=value(P[i],12),b=value(P[j],12),v=value(P[i].map((u,q)=>u+P[j][q]),24),x=v[0]-a[0]-b[0],y=v[1]-a[1]-b[1];pairs.push([x,y]);const g=y-x;
   if(g===0){assert(x>=0,'identical negative controls');continue;}
   let n=-x,d=g;if(d<0){n=-n;d=-d;}
   const div=gcd(n,d);n/=div;d/=div;if(g>0&&n*L[1]>L[0]*d)L=[n,d];if(g<0&&n*U[1]<U[0]*d)U=[n,d];}
   assert(L[0]*U[1]<=U[0]*L[1],'empty mixture interval');
   assert(L[0]===0,'plain triangle bound suffices');
   const controls=pairs.map(([x,y])=>x);assert(controls.every(z=>Number.isSafeInteger(z)&&z>=0),'negative mixed control');zeros+=controls.filter(x=>x===0).length;smallest=Math.min(smallest,...controls.filter(x=>x>0));
   cert.push({mask,pivot:p,simplex:ix,lambda:L,integer_controls:controls});
  }
 }}
 return {schema:'regular-vega-limit-triangle-control-1',sixfold_scaled_slab_volumes:vols,polynomial_patches:cert.length,control_count:10*cert.length,zero_controls:zeros,minimum_positive_control_numerator:smallest,controls:cert};
}
console.log(JSON.stringify(limitCheck(T),null,2));
