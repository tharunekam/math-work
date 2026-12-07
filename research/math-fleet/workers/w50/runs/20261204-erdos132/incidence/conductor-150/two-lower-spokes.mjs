function mirror(n=150,minimum=60000){
 const field=300;let p=0;for(let i=1;!p;i++){const v=i*field+1;if(v<minimum)continue;let ok=true;for(let d=2;d*d<=v;d++)if(v%d===0){ok=false;break;}if(ok)p=v;}
 const mod=(v,m)=>(v%m+m)%m;
 function pow(a,n){let z=1;while(n){if(n%2)z=z*a%p;a=a*a%p;n=Math.floor(n/2);}return z;}
 let r;for(let a=2;!r;a++){const b=pow(a,(p-1)/field);if([2,3,5].every(t=>pow(b,field/t)!==1))r=b;}
 const phases=Array.from({length:field},(_,i)=>pow(r,i));
 function mon(exp,h=0){const a=phases[mod(h,field)],b=phases[mod(-h,field)];return new Map([[exp,[a,b]]]);}
 function put(M,i,a,b){const o=M.get(i)||[0,0],x=mod(o[0]+a,p),y=mod(o[1]+b,p);if(x||y)M.set(i,[x,y]);else M.delete(i);}
 function add(A,B,k=1){const z=new Map(A);for(const [i,[a,b]] of B)put(z,i,k*a,k*b);return z;}
 function conj(A){return new Map([...A].map(([i,[a,b]])=>[-i,[b,a]]));}
 function mul(A,B){const z=new Map();for(const [i,[a,b]] of A)for(const [j,[u,v]] of B)put(z,i+j,a*u,b*v);return z;}
 function rec(A){const a=[...A].filter(([,c])=>c[0]),b=[...conj(A)].filter(([,c])=>c[0]);if(!a.length||!b.length)return true;if(a.length!==b.length)return false;
  a.sort((u,v)=>u[0]-v[0]);b.sort((u,v)=>u[0]-v[0]);const shift=a[0][0]-b[0][0],C=a[0][1][0],D=b[0][1][0];return a.every(([i,[v]],j)=>i-b[j][0]===shift&&(D*v-C*b[j][1][0])%p===0);}
 function equal(A,B){return !add(A,B,-1).size;}
 const O=new Map(),one=mon(0),R=mon(2),E=add(R,mon(4),-1),results=[];
 for(let j=1;j<=n/6;j++){const kappa=mon(0,field*j/n),W=add(E,kappa,-1),BW=conj(W),old=[O,one,kappa,R,E],hits=[];
  for(let k=-16;k<=16;k++)for(let h=0;h<field;h++){const V=mon(k,h),Y=add(E,V);
    
    let ok=true;for(const a of old){const d=add(Y,a,-1);if(!rec(d)&&!rec(mul(d,BW))){ok=false;break;}}
    if(ok)hits.push([k,h]);
  }
  results.push({kappa:j,hits});
 }
 return {field,p,primitive:r,results};
}
const out=[mirror(150,60000),mirror(150,75000)];
for(const r of out)for(const row of r.results)if(JSON.stringify(row.hits)!=='[[2,150],[4,0]]')throw Error('new branch '+JSON.stringify(row));
console.log(JSON.stringify(out,null,2));
