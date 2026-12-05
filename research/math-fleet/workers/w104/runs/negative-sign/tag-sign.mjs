// Node.js 18+; usage: node tag-sign.mjs 257
function folded(h){
 let p0=0n,p1=1n;
 for(let i=1;i<h;i++)[p0,p1]=[p1,p1^(p0<<1n)];
 return p1;
}
function signTest(a){
 if(a<5||a%4!==1)throw Error("expected a>=5, a=1 modulo 4");
 const h=(a+1)/2,n=(h-1)/2,P=folded(h),hi=1n<<BigInt(n);
 const mulT=v=>{v<<=1n;return (v&hi)?v^P:v;};
 const mul=(x,y)=>{let r=0n;while(y){if(y&1n)r^=x;x=mulT(x);y>>=1n;}return r;};
 const pow=(x,j)=>{let r=1n;while(j){if(j%2)r=mul(r,x);j=Math.floor(j/2);if(j)x=mul(x,x);}return r;};
 const trace=v=>{let z=0n;for(let i=0;i<n;i++){z^=(v>>BigInt(i))&1n;v=mulT(v);}return Number(z);};
 const invT=(P^1n)>>1n,advance=pow(invT,h);
 let tag=mulT(1n),first=null;
 for(let j=0;j<n;j++){if(trace(tag)){first=j;break;}tag=mul(tag,advance);}
 const geometric=first===null?"alternating":"symmetric";
 const oddSign=geometric==="alternating" && a%8===5;
 return {a,h,geometric,first_nonzero_moment:first,odd_coset:oddSign,
         even_generic:2*a,odd_generic:2*a-(oddSign?4:0)};
}
function table(limit){
 const rows=[];for(let a=5;a<=limit;a+=4)rows.push(signTest(a));return rows;
}
console.log(JSON.stringify(table(Number(process.argv[2]||257)),null,2));
