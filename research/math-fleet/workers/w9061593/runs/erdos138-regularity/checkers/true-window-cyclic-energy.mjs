// Exact arithmetic replay for the transport of an original progression into a
// zero-extended cyclic host and the resulting ordinary cube-energy bound.
const mod=(a,p)=>(a%p+p)%p;
const probes=[[2,2,5,7],[2,3,7,5],[3,2,7,11],[3,3,11,7],[4,2,11,13]];
const count={windows:0,endpoint_pairs:0,ordinary_cubes:0,unwrapped_vertices:0,
  original_wraps:0,positive_endpoint_scores:0,strict_energy_bounds:0};
function digits(i,base,n){return Array.from({length:n},()=>{const d=i%base;i=Math.floor(i/base);return d;});}
function gaussianSum(v,k){const j=mod(k,4);v[j%2]+=(j<2?1:-1);}
for(const [m,W,pNew,pOld] of probes) for(const config of [0,1,2]){
  const K=m*W, q=[pOld-1,2,1][config],t=[pOld-2,1,0][config],N=2**m;
  // Values use powers of i. The distinguished value 9 is genuine zero.
  const old=j=>{const x=mod(t+q*j,pOld);
    if((x+config)%7===6)return 9;
    return mod((config+1)*x**3+x**2+(x%3===0?2:0),4);};
  const newF=z=>z<K?old(z):9;
  const vertices=Array.from({length:N},(_,u)=>digits(u,2,m));
  const sign=vertices.map(v=>(m-v.reduce((s,x)=>s+x,0))%2?-1:1);
  const B=[0,0],C=[0,0];
  for(let z=0;z<W**(2*m);++z){const j=digits(z,W,2*m);let phase=0,zero=false;
    for(let u=0;u<N;++u){const sum=vertices[u].reduce((s,v,i)=>s+j[i+m*v],0);
      if(sum>=pNew||sum>=K||newF(mod(sum,pNew))!==old(sum))throw Error('window transport');
      ++count.unwrapped_vertices;
      if(t+q*sum>=pOld)++count.original_wraps;
      const a=old(sum);if(a===9){zero=true;}else phase+=sign[u]*a;
    }
    if(!zero)gaussianSum(B,phase);
    ++count.endpoint_pairs;
  }
  for(let z=0;z<pNew**(m+1);++z){const j=digits(z,pNew,m+1);let phase=0,zero=false;
    for(let u=0;u<N;++u){const x=mod(vertices[u].reduce((s,v,i)=>s+v*j[i+1],j[0]),pNew);
      const a=newF(x);if(a===9){zero=true;break;}phase+=sign[u]*a;
    }
    if(!zero)gaussianSum(C,phase);++count.ordinary_cubes;
  }
  if(B[1]||C[1]||B[0]<0||C[0]<0)throw Error('diagonal parity');
  const lhs=BigInt(B[0])**BigInt(N)*BigInt(pNew)**BigInt(m+1);
  const rhs=BigInt(C[0])*BigInt(pNew)**BigInt(2*m*N);
  if(lhs>rhs)throw Error('ordinary energy');
  if(lhs<rhs)++count.strict_energy_bounds;
  if(B[0]>0)++count.positive_endpoint_scores;
  ++count.windows;
}
console.log(JSON.stringify(count));
