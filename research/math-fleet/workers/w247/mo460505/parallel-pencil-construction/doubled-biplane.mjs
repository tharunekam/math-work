import assert from 'node:assert/strict';
const B=Array.from({length:11},(_,i)=>[0,2,6,7,8,10].map(j=>(i+j)%11).sort((x,y)=>x-y));
function f2(eqs,n){const hi=1n<<BigInt(n),p=Array(n).fill(0n),reduce=y=>{for(let i=n-1;i>=0;i--)if(p[i]&&(y>>BigInt(i)&1n))y^=p[i];return y;};for(let x of eqs){x=reduce(x);const z=x&(hi-1n);if(!z){if(x&hi)return null;continue;}p[z.toString(2).length-1]=x;}
function back(s){for(let i=0;i<n;i++)if(p[i]){let t=0;for(let v=s&p[i];v;v&=v-1n)t^=1;if(t)s|=1n<<BigInt(i);}return s&(hi-1n);}
return {point:back(hi),basis:p.flatMap((r,i)=>r?[]:[back(1n<<BigInt(i))])};}

const E=B.map((_,r)=>1n<<BigInt(6*r)),rhs=1n<<66n;
for(let i=0;i<11;i++)for(let j=0;j<i;j++){
 let mask=rhs,met=0;
 for(let b=0;b<11;b++)if(B[b].includes(i)&&B[b].includes(j)){met++;mask^=1n<<BigInt(6*b+B[b].indexOf(i));mask^=1n<<BigInt(6*b+B[b].indexOf(j));}
 assert.equal(met,3);E.push(mask);
}
const r=f2(E,66);assert(r);assert.equal(r.basis.length,10);
const words=[r.point];for(const v of r.basis)words.push(...words.map(u=>u^v));
const counts={};for(const x of words){
 for(const q of E){let h=q&(x|rhs),odd=0;while(h){odd^=1;h&=h-1n;}assert.equal(odd,0);}
 const shape=B.map((_,b)=>{let w=0;for(let i=0;i<6;i++)w+=Number(x>>BigInt(6*b+i)&1n);return Math.min(w,6-w);}).sort((a,b)=>a-b).join('');
 counts[shape]=(counts[shape]||0)+1;
}
assert.deepEqual(counts,{'11111333333':660,'11133333333':220,'11111111111':12,'13333333333':132});
console.log(JSON.stringify({dimension:r.basis.length,solutions:words.length,counts}));
