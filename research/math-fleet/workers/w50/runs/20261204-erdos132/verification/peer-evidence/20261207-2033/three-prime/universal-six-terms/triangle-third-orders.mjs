export function systems(){const Y=[[1,0,0],[2,0,3]],W=[...Y,[0,0,4]]; // triples = A exponent,R exponent,s exponent, where -1=s^3 and -s=s^4
 const Z=[...Y,[0,1,0]],Z3=[...Y,[3,0,0],[0,0,4]];
 const term=(U,V)=>U.flatMap(([a,r,k])=>V.map(([b,t,l])=>[a-b,r-t,k-l]));
 function eq(U,V){const P=term(U,V);return [...P.map(([a,r,k])=>[a,r,0,k]),...P.map(([a,r,k])=>[-a,-r,1,3-k])];}
 return {np:eq(Z,W),mirrorRelative:eq(Z3,W),mirrorPure:eq(Z3,[[0,0,0]])};
}
export function bounds(rows,three){
 const keys=new Set;for(const x of rows)for(const y of rows){const ds=three?[x[0]-y[0],x[1]-y[1],x[2]-y[2]]:[x[0]-y[0],x[2]-y[2]];if(ds.some(x=>x))keys.add(ds.join(','));}
 const v=[...keys].map(x=>x.split(',').map(Number)),d=new Set();for(let i=0;i<v.length;i++)for(let j=0;j<i;j++){const [a,b,c]=v[i],[e,f,g]=v[j];if(!three)d.add(Math.abs(a*f-b*e));else for(let k=0;k<j;k++){const [h,t,u]=v[k];d.add(Math.abs(a*(f*u-g*t)-b*(e*u-g*h)+c*(e*t-f*h)));}}d.delete(0);
 const max=rows.length-2,primes=[3,5,7,11,13,17,19,23].filter(p=>p-2<=max),Ns=new Set;for(let mask=0;mask<2**primes.length;mask++){const p=primes.filter((_,j)=>mask>>j&1);if(p.reduce((u,p)=>u+p-2,0)>max)continue;let rad=2*p.reduce((u,p)=>u*p,1);if(rad%3)rad*=3;for(const dt of d){let n=rad*dt;for(let z=1;z*z<=n;z++)if(n%z===0){if(z%6===0)Ns.add(z);if((n/z)%6===0)Ns.add(n/z);}}}
 return {support:v.length,det:[...d].sort((a,b)=>a-b),orders:[...Ns].sort((a,b)=>a-b)};
}