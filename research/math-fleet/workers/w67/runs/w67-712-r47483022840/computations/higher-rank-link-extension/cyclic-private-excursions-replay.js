function replay(){
function assert(b,msg){if(!b)throw Error(msg)}
function C(n,k){if(k<0||k>n)return 0n;let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a}
function* comps(n,s,cap=Infinity){if(s===0){if(n===0)yield [];return}for(let a=0;a<=Math.min(n,cap);a++)for(const b of comps(n-a,s-1,cap))yield [a,...b]}
function strict(a){let v=0;for(let i=0;i<a.length;i++){v+=a[i];if(v<i+2)return false}return true}
function privateDirect(a,m){let starts=[];for(let j=0;j<a.length;j++){let w=Array.from({length:m},(_,i)=>a[(j+i)%a.length]);if(strict(w))starts.push(j)}return starts.length===1&&starts[0]===0&&a.slice(0,m).reduce((x,y)=>x+y,0)===m+1}
function excursion(b,m){let h=0,d=0;for(let x of b){h+=x-1;d++;if(h<0||d>m)return false;if(h===0)d=0}return h===0}
function* sub(a,n,i=0){if(i===a.length){if(n===0)yield [];return}for(let v=0;v<=Math.min(n,a[i]);v++)for(let tail of sub(a,n-v,i+1))yield [v,...tail]}
function directCount(a,m){let count=0n;for(let f of sub(a,m+1)){if(Array.from({length:a.length},(_,j)=>strict(Array.from({length:m},(_,i)=>f[(j+i)%a.length]))).some(Boolean)){let w=1n;for(let i=0;i<a.length;i++)w*=C(a[i],f[i]);count+=w}}return count}
function weights(m,t,L){let d=[1n];for(let i=1;i<=t;i++){let s=0n;for(let l=1;l<=Math.min(i,m);l++){let w=l===1?BigInt(L):C((l-1)*L,l)/BigInt(l-1);s+=w*d[i-l]}d.push(s)}return d[t]}
let out={outside_patterns:0,window_comparisons:0,explicit_suboccupancy_checks:0,inside_extra_checks:0,recurrence_checks:0,primitive_weight_checks:0,represented_outside_subsets:0n};
for(let m=2;m<=7;m++){
let E=[...comps(m+1,m)].filter(strict);
for(let l=2;l<=m;l++)for(let L=1;L<=5;L++){let w=0n;for(let a of comps(l,l-1,L))if(strict(a))w+=a.reduce((p,x)=>p*C(L,x),1n);assert(w*BigInt(l-1)===C((l-1)*L,l),"primitive");out.primitive_weight_checks++}
for(let t=1;t<=8;t++){
let totals=Array(5).fill(0n);
for(let b of comps(t,t)){
let p=excursion(b,m);out.outside_patterns++;
for(let L=1;L<=5;L++){let w=b.reduce((v,x)=>v*C(L,x),1n);if(p)totals[L-1]+=w;out.represented_outside_subsets+=w}
let selected=m<=4&&t<=6?E:[E[0],E[Math.floor(E.length/2)],E[E.length-1]];
for(let a of selected){let x=a.concat(b);assert(privateDirect(x,m)===p,"window");out.window_comparisons++;if(m<=3&&t<=5){assert((directCount(x,m)===1n)===p,"physical");out.explicit_suboccupancy_checks++}}
if(p)assert(b[0]>=1,"first outside mandatory");
}
for(let L=1;L<=5;L++){assert(totals[L-1]===weights(m,t,L),"recurrence");out.recurrence_checks++}
if(m<=4&&t<=4)for(let a of E)for(let extra of comps(t,m+t)){if(extra.slice(0,m).some(Boolean)){let x=a.concat(Array(t).fill(0)).map((v,i)=>v+extra[i]);assert(directCount(x,m)>=2n,"inside extra");out.inside_extra_checks++}}
}
}
return Object.fromEntries(Object.entries(out).map(([k,v])=>[k,typeof v==="bigint"?v.toString():v]))
}
console.log(JSON.stringify(replay(),null,2));
