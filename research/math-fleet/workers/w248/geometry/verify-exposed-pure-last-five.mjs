import fs from 'node:fs';
function signedTail(n,expected,last=3){
 const mod=x=>{const q=x%n;return q<0?q+n:q;},eu=(a,b)=>{let x=1,y=0,u=0,v=1;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,u]=[u,x-q*u];[y,v]=[v,y-q*v]}return [a,x,y]};
 const col=new Int32Array(n*n),aa=new Int32Array(n*n),cc=new Int32Array(n*n),uu=new Int32Array(n*n),vv=new Int32Array(n*n);let N=0;
 for(let a=0;a<n;a++)for(let c=0;c<n;c++){const w=a*n+c,neg=mod(-a)*n+mod(-c);if(w>=neg)continue;const [k,u,v]=eu(a,c),[one,s]=eu(k,n);if(one!==1)continue;
   col[w]=N+1;col[neg]=-N-1;aa[N]=a;cc[N]=c;uu[N]=mod(u*s);vv[N]=mod(v*s);N++;}
 const Q=N*n,W=Math.ceil(Q/32),seen=new Uint32Array(W);let A=new Uint32Array(W),B=new Uint32Array(W);
 const pure=col[n]-1,mixed=col[1]-1;if(aa[pure]!==1||cc[pure]!==0||uu[pure]!==1||aa[mixed]!==0||cc[mixed]!==1||vv[mixed]!==1)throw Error("canonical columns");
 const ep=new Array(n).fill(-1),es=new Array(n).fill(-1),D=expected.length-1;const proj=[],terminal=[],layers=Array.from({length:D+1},()=>[]);let level=0,number=1,reached=0;const id=pure*n;seen[id>>>5]|=1<<(id&31);A[id>>>5]|=1<<(id&31);
 function mark(y){const w=y>>>5,m=1<<(y&31);if(!(seen[w]&m)){seen[w]|=m;B[w]|=m;number++;}}
 while(number){proj.push(number);reached+=number;number=0;
  for(let w=0;w<W;w++){let bits=A[w];A[w]=0;while(bits){const bit=bits&-bits,j=(w<<5)+31-Math.clz32(bit);bits^=bit;const t=j%n,i=(j-t)/n,a=aa[i],c=cc[i],b=mod(t*a-vv[i]),d=mod(t*c+uu[i]);if(i===pure)ep[t]=level;if(i===mixed)es[t]=level;if(level>=D-last&&i!==pure)layers[level].push([a,b,c,d],[mod(-a),mod(-b),mod(-c),mod(-d)]);
    mark(t+1===n?j+1-n:j+1);mark(t===0?j+n-1:j-1);
    const rr=col[b*n+d],ix=Math.abs(rr)-1,r=mod((rr<0?1:-1)*(uu[ix]*a+vv[ix]*c));mark(ix*n+r);
   }}[A,B]=[B,A];level++;
 }
 if(reached!==Q||ep.includes(-1)||es.includes(-1))throw Error("unreached");
 const full=Array.from({length:Math.max(proj.length,D+1,Math.max(...es)+2)},(_,i)=>2*(proj[i]||0));
 const pureDist=[];for(let k=0;k<n;k++){const neg=1+es[k],pos=Math.min(k,n-k,neg);if(Math.min(neg,pos)!==ep[k])throw Error("pure projection at "+n+","+k);full[ep[k]]-=2;full[neg]++;full[pos]++;pureDist.push([pos,neg]);if(pos>=D-last)layers[pos].push([1,k,0,1]);if(neg>=D-last)layers[neg].push([n-1,mod(-k),0,n-1]);}
 while(full.at(-1)===0)full.pop();if(full.join()!==expected.join()||layers.slice(Math.max(0,D-last)).some((list,j)=>list.length!==full[Math.max(0,D-last)+j]))throw Error("complete immutable signed profile mismatch at "+n);
 return {n,D,terminal:layers[D].length,zero:layers[D].filter(y=>y.includes(0)).length,matrices:layers[D],pure_radius:pureDist,layers:layers.slice(Math.max(0,D-last))};
}
function transferCheck(r,h,last=2){const {n,D,layers,pure_radius}=r,m=x=>(x%n+n)%n,isPure=([a,b,c,d])=>c===0&&a===d&&(a===1||a===n-1);const p=new Array(D+1).fill(0),v=new Array(D+1).fill(0);for(let k=0;k<n;k++){const [a,b]=pure_radius[k];p[a]++;p[b]++;if(pure_radius[(k+1)%n][1]<=b&&pure_radius[(k+n-1)%n][1]<=b)v[b]++}const U=[],out=[];let nNext=0;
 for(let i=0;i<=Math.min(D-3,last);i++){const j=D-i,L=layers.at(-1-i),now=L.filter(z=>!isPure(z));for(const item of now)U.push(item);const sets=new Map;for(const [a,b,c,d]of U){let z=sets.get(c);if(!z){z={I:new Set,L:new Set,R:new Set};sets.set(c,z)}const key=(a,b,d)=>(a*n+b)*n+d;z.I.add(key(a,b,d));for(const s of [-1,0,1]){z.L.add(key(m(a+s*c),m(b+s*d),d));z.R.add(key(a,m(b+s*a),m(d+s*c)));}}
 let size=0,ordinary=0;for(const[c,z]of sets){const both=new Set([...z.L,...z.R]).size;ordinary+=both;size+=[1,n-1].includes(c)?Math.max(z.L.size,z.R.size):both;}
 const bulkNew=size-U.length,lower=bulkNew+p[j-1]+2*v[j];if(lower>h[j-1])throw Error('bound exceeds true previous '+[n,j,lower,h[j-1]]);out.push({n,rank:j,distanceFromDiameter:i,current:h[j],previous:h[j-1],nonpureUpper:U.length,pureCurrent:p[j],purePrevious:p[j-1],exposedNegative:v[j],restrictedClosed:size,allTranslationClosed:ordinary,certifiedPreviousLower:lower,pureBudget:nNext+p[j-1]+2*v[j]-p[j],bulkDoubles:size>=2*U.length,certifiesStep:lower>=h[j]});nNext=U.length;
 }return out;}
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');const hist=read('../enumeration/signed-sphere-polynomials-2-1024.csv').trim().split('\n').slice(1).map(l=>l.split(',').map(Number));const rows=[];for(let n=3;n<=199;n++){const h=hist[n-2].slice(1),r=signedTail(n,h,4);rows.push(...transferCheck(r,h,4));}const keys=Object.keys(rows[0]);const csv=[keys.join(','),...rows.map(r=>keys.map(k=>r[k]).join(','))].join('\n')+'\n';if(csv!==read('exposed-pure-last-five.csv'))throw Error('signed last-five replay mismatch');console.log('Verified '+rows.length+' physical signed upper-tail rows.');
