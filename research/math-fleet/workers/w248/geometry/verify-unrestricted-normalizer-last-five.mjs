import fs from 'node:fs';
function normalizerTail(n,expected,last=3){
 const mod=x=>{const q=x%n;return q<0?q+n:q;},eu=(a,b)=>{let x=1,y=0,u=0,v=1;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,u]=[u,x-q*u];[y,v]=[v,y-q*v]}return [a,x,y]};
 const col=new Int32Array(n*n),aa=new Int32Array(n*n),cc=new Int32Array(n*n),uu=new Int32Array(n*n),vv=new Int32Array(n*n);let N=0;
 for(let a=0;a<n;a++)for(let c=0;c<n;c++){const w=a*n+c,neg=mod(-a)*n+mod(-c);if(w>=neg)continue;const [k,u,v]=eu(a,c),[one,s]=eu(k,n);if(one!==1)continue;
   col[w]=N+1;col[neg]=-N-1;aa[N]=a;cc[N]=c;uu[N]=mod(u*s);vv[N]=mod(v*s);N++;}
 const normalRows=new Map;for(let i=0;i<N;i++){const a=aa[i];if(cc[i]===0&&a!==1&&(a*a%n===1||a*a%n===n-1))normalRows.set(a,new Int16Array(n).fill(-1));}
 const Q=N*n,W=Math.ceil(Q/32),seen=new Uint32Array(W);let A=new Uint32Array(W),B=new Uint32Array(W);
 const pure=col[n]-1,mixed=col[1]-1;if(aa[pure]!==1||cc[pure]!==0||uu[pure]!==1||aa[mixed]!==0||cc[mixed]!==1||vv[mixed]!==1)throw Error("canonical columns");
 const ep=new Array(n).fill(-1),es=new Array(n).fill(-1),D=expected.length-1;const proj=[],terminal=[],layers=Array.from({length:D+1},()=>[]);let level=0,number=1,reached=0;const id=pure*n;seen[id>>>5]|=1<<(id&31);A[id>>>5]|=1<<(id&31);
 function mark(y){const w=y>>>5,m=1<<(y&31);if(!(seen[w]&m)){seen[w]|=m;B[w]|=m;number++;}}
 while(number){proj.push(number);reached+=number;number=0;
  for(let w=0;w<W;w++){let bits=A[w];A[w]=0;while(bits){const bit=bits&-bits,j=(w<<5)+31-Math.clz32(bit);bits^=bit;const t=j%n,i=(j-t)/n,a=aa[i],c=cc[i],b=mod(t*a-vv[i]),d=mod(t*c+uu[i]);if(c===0&&normalRows.has(a))normalRows.get(a)[t]=level;if(i===pure)ep[t]=level;if(i===mixed)es[t]=level;if(level>=D-last&&i!==pure)layers[level].push([a,b,c,d],[mod(-a),mod(-b),mod(-c),mod(-d)]);
    mark(t+1===n?j+1-n:j+1);mark(t===0?j+n-1:j-1);
    const rr=col[b*n+d],ix=Math.abs(rr)-1,r=mod((rr<0?1:-1)*(uu[ix]*a+vv[ix]*c));mark(ix*n+r);
   }}[A,B]=[B,A];level++;
 }
 if(reached!==Q||ep.includes(-1)||es.includes(-1))throw Error("unreached");
 const full=Array.from({length:Math.max(proj.length,D+1,Math.max(...es)+2)},(_,i)=>2*(proj[i]||0));
 const pureDist=[];for(let k=0;k<n;k++){const neg=1+es[k],pos=Math.min(k,n-k,neg);if(Math.min(neg,pos)!==ep[k])throw Error("pure projection at "+n+","+k);full[ep[k]]-=2;full[neg]++;full[pos]++;pureDist.push([pos,neg]);if(pos>=D-last)layers[pos].push([1,k,0,1]);if(neg>=D-last)layers[neg].push([n-1,mod(-k),0,n-1]);}
 while(full.at(-1)===0)full.pop();if(full.join()!==expected.join()||layers.slice(Math.max(0,D-last)).some((list,j)=>list.length!==full[Math.max(0,D-last)+j]))throw Error("complete immutable signed profile mismatch at "+n);
 return {n,D,terminal:layers[D].length,zero:layers[D].filter(y=>y.includes(0)).length,matrices:layers[D],pure_radius:pureDist,normal_profiles:[[n-1,pureDist.map(z=>z[1])],...[...normalRows].map(([a,z])=>[a,[...z]])],layers:layers.slice(Math.max(0,D-last))};
}
function fullNormalizerBound(r,h,last=4){const{n,D,layers,normal_profiles,pure_radius}=r,mod=x=>(x%n+n)%n,unitSquare=c=>c*c%n===1||c*c%n===n-1,isin=([a,b,c,d])=>c===0&&unitSquare(a),key=y=>((y[0]*n+y[1])*n+y[2])*n+y[3],up=new Set,bnd=new Set,p=new Array(D+1).fill(0);for(const [a,depth] of normal_profiles){for(let k=0;k<n;k++)p[depth[k]]+=(a===n-1?1:2);}for(const [v]of pure_radius)p[v]++;
const rows=[];for(let offset=0;offset<=Math.min(D-3,last);offset++){const d=D-offset,L=layers.at(-1-offset);let contacts=0;
for(const y of L){const [a,b,c,e]=y;if(isin(y))continue;up.add(key(y));bnd.add(key(y));for(const s of [1,-1]){bnd.add(key([mod(a+s*c),mod(b+s*e),c,e]));bnd.add(key([a,mod(b+s*a),c,mod(e+s*c)]));}if(unitSquare(c)){if(a===c||a===mod(-c))contacts++;if(e===c||e===mod(-c))contacts++;}}
const mixed=new Set,exp=new Set;let v=0,vdiag=0;
for(const[a,dep]of normal_profiles){const e=unitSquare(a)&&a*a%n===1?a:mod(-a);for(let k=0;k<n;k++){if(dep[k]!==d)continue;const spot=dep[(k+1)%n]<=d&&dep[(k+n-1)%n]<=d;if(spot){v++;if(!k)vdiag++}const b=mod(a*k);for(const s of [1,-1])for(const y of [[0,-e,a,b],[b,-a,e,0]]){const z=key(y.map(t=>mod(s*t)));mixed.add(z);if(spot)exp.add(z);}}}
const clear=new Set([...mixed].filter(k=>!bnd.has(k))),newExp=[...exp].filter(k=>!bnd.has(k)).length;const easy=Math.max(0,4*v-2*vdiag-contacts),raw=bnd.size-up.size+p[d-1],bound=raw+clear.size;
if(easy>newExp||bound>h[d-1])throw Error('false signed lower bound '+[n,d,easy,newExp,bound,h[d-1]]);
rows.push({n,rank:d,offset,current:h[d],previous:h[d-1],normalPresent:p[d],normalPrevious:p[d-1],nonNormalUpper:up.size,bilateralClosed:bnd.size,exposed:v,exposedDiagonal:vdiag,possibleCrossContacts:contacts,exposedBoundaryOutside:newExp,allMixedBoundaryOutside:clear.size,coarseBound:raw+easy,exactBound:bound});}return rows;}
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');const h=read('../enumeration/signed-sphere-polynomials-2-1024.csv').trim().split('\n').slice(1).map(l=>l.split(',').map(Number));const rows=[];for(let n=3;n<=199;n++){const y=h[n-2].slice(1);rows.push(...fullNormalizerBound(normalizerTail(n,y,4),y,4));}const keys=Object.keys(rows[0]);if([keys.join(','),...rows.map(r=>keys.map(k=>r[k]).join(','))].join('\n')+'\n'!==read('unrestricted-normalizer-last-five.csv'))throw Error('original arithmetic tail replay');console.log('Verified '+rows.length+' complete original exposure comparisons.');
