// Compute exact signed endpoints from one full projective Cayley walk.
// Requires Node.js; all loops use integral arithmetic within signed 32-bit index range.
import fs from 'node:fs';
function fastProjective(n,expected){
 const mod=x=>{const q=x%n;return q<0?q+n:q;},eu=(a,b)=>{let x=1,y=0,u=0,v=1;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,u]=[u,x-q*u];[y,v]=[v,y-q*v]}return [a,x,y]};
 const col=new Int32Array(n*n),aa=new Int32Array(n*n),cc=new Int32Array(n*n),uu=new Int32Array(n*n),vv=new Int32Array(n*n);let N=0;
 for(let a=0;a<n;a++)for(let c=0;c<n;c++){const w=a*n+c,neg=mod(-a)*n+mod(-c);if(w>=neg)continue;const [k,u,v]=eu(a,c),[one,s]=eu(k,n);if(one!==1)continue;
   col[w]=N+1;col[neg]=-N-1;aa[N]=a;cc[N]=c;uu[N]=mod(u*s);vv[N]=mod(v*s);N++;}
 const Q=N*n,W=Math.ceil(Q/32),seen=new Uint32Array(W);let A=new Uint32Array(W),B=new Uint32Array(W);
 const pure=col[n]-1,mixed=col[1]-1;if(aa[pure]!==1||cc[pure]!==0||uu[pure]!==1||aa[mixed]!==0||cc[mixed]!==1||vv[mixed]!==1)throw Error("canonical columns");
 const ep=new Array(n).fill(-1),es=new Array(n).fill(-1),D=expected.length-1;const proj=[],terminal=[];let level=0,number=1,reached=0;const id=pure*n;seen[id>>>5]|=1<<(id&31);A[id>>>5]|=1<<(id&31);
 function mark(y){const w=y>>>5,m=1<<(y&31);if(!(seen[w]&m)){seen[w]|=m;B[w]|=m;number++;}}
 while(number){proj.push(number);reached+=number;number=0;
  for(let w=0;w<W;w++){let bits=A[w];A[w]=0;while(bits){const bit=bits&-bits,j=(w<<5)+31-Math.clz32(bit);bits^=bit;const t=j%n,i=(j-t)/n,a=aa[i],c=cc[i],b=mod(t*a-vv[i]),d=mod(t*c+uu[i]);if(i===pure)ep[t]=level;if(i===mixed)es[t]=level;if(level===D&&i!==pure)terminal.push([a,b,c,d],[mod(-a),mod(-b),mod(-c),mod(-d)]);
    mark(t+1===n?j+1-n:j+1);mark(t===0?j+n-1:j-1);
    const rr=col[b*n+d],ix=Math.abs(rr)-1,r=mod((rr<0?1:-1)*(uu[ix]*a+vv[ix]*c));mark(ix*n+r);
   }}[A,B]=[B,A];level++;
 }
 if(reached!==Q||ep.includes(-1)||es.includes(-1))throw Error("unreached");
 const full=Array.from({length:Math.max(proj.length,D+1,Math.max(...es)+2)},(_,i)=>2*(proj[i]||0));
 const pureDist=[];for(let k=0;k<n;k++){const neg=1+es[k],pos=Math.min(k,n-k,neg);if(Math.min(neg,pos)!==ep[k])throw Error("pure projection at "+n+","+k);full[ep[k]]-=2;full[neg]++;full[pos]++;pureDist.push([pos,neg]);if(pos===D)terminal.push([1,k,0,1]);if(neg===D)terminal.push([n-1,mod(-k),0,n-1]);}
 while(full.at(-1)===0)full.pop();if(full.join()!==expected.join()||terminal.length!==full[D])throw Error("complete immutable signed profile mismatch at "+n);
 return {n,D,terminal:terminal.length,zero:terminal.filter(y=>y.includes(0)).length,matrices:terminal,pure_radius: pureDist};
}
const archive=fs.readFileSync(new URL('signed-sphere-polynomials-2-1024.csv',import.meta.url),'utf8').trim().split('\n').slice(1).map(l=>l.split(',').map(Number));for(const arg of process.argv.slice(2)){const n=Number(arg);if(!Number.isInteger(n)||n<3||n>1024)throw Error('choose 3 through 1024');const row=archive[n-2];if(row[0]!==n)throw Error('archive index');console.log(JSON.stringify(fastProjective(n,row.slice(1))));}
