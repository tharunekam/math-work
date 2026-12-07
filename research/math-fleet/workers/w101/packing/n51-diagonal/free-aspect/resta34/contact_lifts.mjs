export function contactGraph(tiles) {
 function axis(axis) {
  const walls=new Map(), ends=new Map(),original=[];
  for(const [id,x,y,w,h]of tiles){const u=axis==='x'?x:y,du=axis==='x'?w:h,t=axis==='x'?y:x,dt=axis==='x'?h:w;
   for(let side=0;side<2;side++){const v=u+side*du;if(!walls.has(v))walls.set(v,[]);walls.get(v).push([t,t+dt,id,side]);}}
  for(const v of [...walls.keys()].sort((a,b)=>a-b)){let to=-1,index=-1;for(let [lo,hi,id,side]of walls.get(v).sort((a,b)=>a[0]-b[0])){if(lo>to){index=original.length;original.push(v);to=lo;}to=Math.max(to,hi);ends.set(id+','+side,index);}}
  return {ends,original};
 }
 const X=axis('x'),Y=axis('y'),nx=X.original.length,ny=Y.original.length;
 const expr=(dim,i)=>i===0?-1:(dim==='x'?i-1:nx-1+i-1);
 let rows=[],regions=[];const n=nx+ny-2;
 for(const [id,x,y,w,h] of tiles){const e0=expr('x',X.ends.get(id+',0')),e1=expr('x',X.ends.get(id+',1')),f0=expr('y',Y.ends.get(id+',0')),f1=expr('y',Y.ends.get(id+',1'));let row=Array(n).fill(0);for(const [i,s]of [[e0,-1],[e1,1],[f0,1],[f1,-1]])if(i>=0)row[i]+=s;rows.push(row);regions.push([e0,e1,f0,f1]);}
 let last=Array(n).fill(0);last[expr('x',nx-1)]=1;last[expr('y',ny-1)]=-1;rows.push(last);
 return {rows,regions,x:X.original,y:Y.original,origin:[...X.original.slice(1),...Y.original.slice(1)],signs:tiles.map(t=>t[3]-t[4]),endx:expr('x',nx-1),endy:expr('y',ny-1)};
}
export function inverseInteger(A) {
 const n=A.length;if(A.some(r=>r.length!==n))throw Error('Nonsquare matrix');
 const M=A.map((r,i)=>r.map(BigInt).concat(Array.from({length:n},(_,j)=>BigInt(i===j))));
 let prev=1n;
 for(let k=0;k<n;k++){
  let i=k;while(i<n&&M[i][k]===0n)i++;if(i===n)return null;
  if(i!==k)[M[k],M[i]]=[M[i],M[k]];
  const p=M[k][k];for(let r=0;r<n;r++){if(r===k)continue;const v=M[r][k];
   for(let j=0;j<2*n;j++)if(j!==k){const value=M[r][j]*p-v*M[k][j];if(value%prev)throw Error('Nonexact Bareiss division');M[r][j]=value/prev;}M[r][k]=0n;}prev=p;
 }
 const den=M[0][0],num=M.map(r=>r.slice(n));for(let i=0;i<n;i++)for(let j=0;j<n;j++){let s=0n;for(let k=0;k<n;k++)s+=BigInt(A[i][k])*num[k][j];if(s!==(i===j?den:0n))throw Error('Inverse mismatch');}
 return {den:den.toString(),num:num.map(r=>r.map(x=>x.toString()))};
}
export function enumerateOblongs(G,inv,cap=512) {
 const D=Number(inv.den), B=inv.num.map(r=>r.map(Number)),m=B.length-1,n=B.length,s=m>>1;
 if(m>42||D<1||B.flat().some(v=>!Number.isSafeInteger(v)))throw Error('Unsupported integer range');
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);let pivot=B.findIndex(r=>r.some(w=>gcd(w,D)===1));if(pivot<0)throw Error('No single primitive pivot');
 const row=B[pivot],mod=x=>((x%D)+D)%D, gl=(a,b)=>b?gl(b,a%b):Math.abs(a);const squareParity=B.map((r,i)=>[i,mod(r.slice(0,-1).reduce((s,a)=>s+a,0))%2]).filter(r=>r[1]===1).map(r=>r[0]);
 function half(start,length){const num=1<<length,table=new Int32Array(num*n);for(let i=0;i<n;i++)table[i]=-B[i].slice(start,start+length).reduce((v,b)=>v+b,0);
 for(let k=1;k<num;k++){const bit=k&-k,col=start+31-Math.clz32(bit),prev=(k-bit)*n;for(let i=0;i<n;i++){let v=table[prev+i]+2*B[i][col];if(v>2147483647||v< -2147483648)throw Error('Signed half-vector overflow');table[k*n+i]=v;}}
 return table;}
 const L=half(0,s),R=half(s,m-s),buckets=Array.from({length:D},()=>[]);for(let i=0;i<1<<s;i++)buckets[mod(L[i*n+pivot])].push(i);
 const x=new Int32Array(n),signatures=new Set(),outputs=[],sizes={},counts={congruent:0,all_integral:0,positive_oblongs:0,distinct_subtiles:0,geometrically_valid:0,within_cap:0};
 const p=(i,sign)=>i<0?0:x[i]*sign;
 for(let j=0;j<(1<<(m-s));j++){const off=j*n;for(let i of buckets[mod(row[m]-R[off+pivot])]){counts.congruent++;const oi=i*n;let valid=true;
 for(let t=0;t<n;t++){const v=L[oi+t]+R[off+t]-B[t][m];if(v%D){valid=false;break;}x[t]=v/D;}if(!valid)continue;counts.all_integral++;
 const sign=x[G.endx]>0?1:-1,W=x[G.endx]*sign,H=x[G.endy]*sign;
 if(W<=0||H<=0||Math.abs(W-H)!==1)continue;
 const ids=[],boxes=[],pool=new Set();let area=0,unique=true;
 for(let l=0;l<m;l++){const [a,b,c,d]=G.regions[l],X=p(a,sign),Y=p(c,sign),w=p(b,sign)-X,h=p(d,sign)-Y,k=Math.min(w,h);
 if(w<=0||h<=0||Math.abs(w-h)!==1||X<0||Y<0||X+w>W||Y+h>H){valid=false;break;}
 if(pool.has(k))unique=false;pool.add(k);ids.push(k);boxes.push([X,Y,w,h]);area+=w*h;}
 if(!valid)continue;counts.positive_oblongs++;if(!unique)continue;counts.distinct_subtiles++;if(area!==W*H)continue;
 for(let a=0;a<m&&valid;a++)for(let b=0;b<a;b++){let [u,v,w,h]=boxes[a],[u2,v2,w2,h2]=boxes[b];if(!(u+w<=u2||u2+w2<=u||v+h<=v2||v2+h2<=v)){valid=false;break;}}
 if(!valid)continue;counts.geometrically_valid++;const K=Math.min(W,H);sizes[K]=(sizes[K]||0)+1;if(K>cap)continue;
 counts.within_cap++;let mask=0n;for(let k of ids)mask|=1n<<BigInt(k-1);const hex=mask.toString(16),key=K+'/'+hex;if(!signatures.has(key)){signatures.add(key);outputs.push([K,hex,i,j,sign]);}
 }}
 return {variables:n,tiles:m,determinant:D,pivot_row:pivot,possible_patterns:2**m,square_parity_rows:squareParity,counts,parent_frequencies:sizes,out:outputs};
}
