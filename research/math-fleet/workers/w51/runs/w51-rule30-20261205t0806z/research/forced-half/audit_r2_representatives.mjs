function Q(k){const n=4**k,T=[new Uint32Array(n),new Uint32Array(n)];for(let s=0;s<n;s++)for(let b=0;b<2;b++){let t=0,c=b;for(let j=0;j<k;j++){let v=s>>(2*j)&3;t|=((v&1)*2+(c^Number(!!v)))<<(2*j);c=v&1}T[b][s]=t}let colors=Uint32Array.from({length:n},(_,s)=>s),hist=[n];for(;;){let m=new Map,ns=colors.map((_,s)=>{let key=colors[T[0][s]]*n+colors[T[1][s]];if(!m.has(key))m.set(key,m.size);return m.get(key)});if(m.size===hist.at(-1))break;hist.push(m.size);colors=ns}let reps=[];for(let s=0;s<n;s++)reps[colors[s]]??=s;let F=T.map(t=>Uint32Array.from(reps,s=>colors[t[s]]));return{T,colors,hist,F,reps}}
function pack(w,b,k){let s=0;for(let t=0;t<k;t++)s+=(((w>>t&1)*2)+(b>>t&1))*4**(k-1-t);return s}
function f(n,b){return (n>>1n)^(n|((n<<1n)|BigInt(b)))}
function lift(y,w,b,k,width){let z=y;for(let t=k-1;t>=0;t--){let p=w>>t&1,c=b>>t&1,out=0n;for(let j=0;j<width;j++){out|=BigInt(c)<<BigInt(j);let e=Number(z>>BigInt(j)&1n)^(p|c);p=c;c=e}z=out}return z}
const rows=[];for(let k=8;k<=9;k++){const {colors}=Q(k),N=2**k;let samples=0,changed=0,safe24=0;
for(const [period,z]of [[2,1],[3,1],[3,3],[4,1],[5,3],[7,1],[8,17],[9,85]]){const wbit=t=>z>>(t%period)&1;let wall=0,follow=0;for(let i=0;i<k;i++){wall|=wbit(i)<<i;follow|=wbit(i+1)<<i}const reduced=new Map;
for(let b=0;b<N;b++){if((~(b^follow)&wall)!==0)continue;let label=colors[pack(wall,b,k)];if(!reduced.has(label))reduced.set(label,b)}
for(let seed=0;seed<4096;seed++){let u=BigInt(seed),y=u,b=0;for(let i=0;i<k;i++){b|=Number(y&1n)<<i;y=f(y,wbit(i))}if((~(b^follow)&wall)!==0)continue;samples++;
let c=reduced.get(colors[pack(wall,b,k)]);if(c===undefined)throw Error("missing representative");let v=lift(y,wall,c,k,56);if((u>>BigInt(k))!==(v>>BigInt(k)))throw Error("lost common finite tail");
if(c!==b)changed++;let h=v,obs=0;for(let i=0;i<k;i++){obs|=Number(h&1n)<<i;h=f(h,wbit(i))}
if(obs!==c||h!==y)throw Error("incorrect replacement");let tx=y,ok=true;for(let i=k;i<24;i++){if(wbit(i)&&Number(tx&1n)===wbit(i+1))ok=false;tx=f(tx,wbit(i))}if(ok)safe24++}}
rows.push({depth:k,eligible_finite_seeds:samples,replaced_distinct:changed,valid_through_24:safe24})}
console.log(JSON.stringify({seed_range:[0,4095],word_periods:[2,3,3,4,5,7,8,9],finite_checks:rows,scope:"finite samples; no all-time avoiding seed asserted"},null,2));
