// Independently replay the nine-witness certificate using BigInt
// truth tables, then check all 262144 words by scalar transitions.
const k=5,width=18,N=2**width,mask=(1n<<BigInt(N))-1n;
const chosen=[0,714,136,277,89,324,326,37,20];
const planes=[];
for(let h=0;h<width;h++){let z=0n;const u=1<<h,group=(1n<<BigInt(u))-1n;for(let l=u;l<N;l+=2*u)z|=group<<BigInt(l);planes.push(z)}
const lift=n=>Array.from({length:k},(_,j)=>[((n>>(2*j+1))&1)?mask:0n,((n>>(2*j))&1)?mask:0n]);
const images=n=>{let s=lift(n);for(let v of planes){const o=[];for(const[l,c]of s){o.push([c,v^(c|l)]);v=c}s=o}return s};
const base=images(0);let d=0n;
for(const n of chosen.slice(1)){const q=images(n);for(let j=0;j<k;j++)d|=(base[j][0]^q[j][0])|(base[j][1]^q[j][1])}
if(d!==mask)throw Error("some word survived the packed pass");
const T=[[],[]];for(let s=0;s<4**k;s++)for(let v=0;v<2;v++){let b=v,a=0;for(let j=0;j<k;j++){const l=s>>(2*j+1)&1,c=s>>(2*j)&1;a|=((c<<1)|(b^(c|l)))<<(2*j);b=c}T[v][s]=a}
const tables=chosen.map(s=>{let a=Uint16Array.of(s);for(let h=0;h<width;h++){const q=new Uint16Array(a.length*2);for(let i=0;i<a.length;i++){q[i]=T[0][a[i]];q[i+a.length]=T[1][a[i]]}a=q}return a});
const remaining=[];let alive=Array.from({length:N},(_,i)=>i);
for(const t of tables.slice(1)){alive=alive.filter(i=>t[i]===tables[0][i]);remaining.push(alive.length)}
if(alive.length)throw Error("some word survived the scalar pass");
console.log(JSON.stringify({length:width,words:N,starting_stacks:chosen,survivors_after_each_addition:remaining,packed_separated_bits:N,packing:"least-significant code bit is the first spatial input; least-significant pair describes the terminal-facing layer"},null,2));