import {readFileSync} from 'node:fs';
function closurePaletteAudit(s){
 const {blocks,R,k}=s,P=[];for(let y=-R;y<=R;y++)for(let x=-R;x<=R;x++)if(x*x+y*y<=R*R)P.push([x,y]);
 const N=P.length,bit=P.map((_,i)=>1n<<BigInt(i)),index=new Map(bit.map((v,i)=>[v,i])),all=(1n<<BigInt(N))-1n;
 const roots=blocks.map(B=>B.map(p=>[p,Array.from({length:p},(_,i)=>i).find(i=>(i*i+1)%p===0)]));
 const edge=([x,y],[u,v])=>(x!==u||y!==v)&&roots.every(B=>B.some(([p,t])=>((x-u)+t*(y-v))%p===0||((x-u)-t*(y-v))%p===0));
 const ns=P.map(a=>P.reduce((m,c,j)=>edge(a,c)?m|bit[j]:m,0n));
 function ids(x){let a=[];while(x){let v=x&-x;a.push(index.get(v));x-=v}return a}
 function close(x){let v=all;for(const j of ids(x)){v&=ns[j];if(!v)break}return v}
 function enough(x){for(let i=0;i<k;i++){if(!x)return false;x&=x-1n}return true}
 function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
 function q(i,j){let x=BigInt(P[i][0]),y=BigInt(P[i][1]),u=BigInt(P[j][0]),v=BigInt(P[j][1]);return x*x+y*y+u*u+v*v-2n*(x*u+y*v)}
 function combos(a,f,i=0,t=[]){if(t.length===k){f(t);return}for(let j=i;j<=a.length-(k-t.length);j++)combos(a,f,j+1,[...t,a[j]])}
 let balanced=0,primitive=0,pairChecks=0,paletteDistribution={},primitivePaletteDistribution={},concepts=0,canonicalA=0;
 function visit(U,V,start){
  concepts++;if(enough(U)){let u=ids(U),v=ids(V);combos(u,A=>{let m=A.reduce((z,i)=>z|bit[i],0n);if(close(m)!==V)return;canonicalA++;combos(v,B=>{let norms=new Set(),g=0n;for(const a of A)for(const b of B){let d=q(a,b);norms.add(d);g=gcd(g,d);pairChecks++}let c=norms.size;balanced++;paletteDistribution[c]=(paletteDistribution[c]||0)+1;if(g===1n){primitive++;primitivePaletteDistribution[c]=(primitivePaletteDistribution[c]||0)+1}})})}
  for(let i=start;i<N;i++){if(U&bit[i])continue;let C=V&ns[i];if(!enough(C))continue;let D=close(C);if((D&(bit[i]-1n))===(U&(bit[i]-1n)))visit(D,C,i+1)}
 }
 visit(0n,all,0);
 for(const [name,value] of Object.entries({balanced,primitive,pairChecks,paletteDistribution,primitivePaletteDistribution}))if(JSON.stringify(value)!==JSON.stringify(s[name]))throw Error(name);
 return {blocks,R,k,concepts,canonicalA,balanced,primitive,pairChecks,paletteDistribution,primitivePaletteDistribution};
}
const s=JSON.parse(readFileSync(new URL('./palette-optimum-results.json',import.meta.url),'utf8'));
console.log(JSON.stringify(s.map(closurePaletteAudit),null,2));
