function test(){
const n=17,mask=(1<<n)-1,red=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>(j-i+n)%n).reduce((a,d,j)=>a|([1,2,4,8,9,13,15,16].includes(d)?1<<j:0),0)),blue=red.map((r,i)=>mask^(r|(1<<i)));
function pc(x){let c=0;while(x){x&=x-1;c++}return c}
function edge(a,s){for(let x=s;x;x&=x-1){let v=31-Math.clz32(x&-x);if(a[v]&s)return true}return false}
function triangle(a,s){for(let x=s;x;x&=x-1){let v=31-Math.clz32(x&-x);if(edge(a,a[v]&s))return true}return false}
function matching(a,s,memo){if(!s)return 0;if(memo.has(s))return memo.get(s);let bit=s&-s,v=31-Math.clz32(bit),t=s^bit,best=matching(a,t,memo);for(let x=a[v]&t;x;x&=x-1)best=Math.max(best,1+matching(a,t^(x&-x),memo));memo.set(s,best);return best}
function restricted(a,s,flips){if(!edge(a,s))return 0;for(const x of flips)if(!edge(a,s&~x))return 1;for(let i=0;i<flips.length;i++)for(let j=i+1;j<flips.length;j++)if(!edge(a,s&~(flips[i]|flips[j])))return 2;return 3}
const mr=new Map,mb=new Map;const rows=Array.from({length:10},(_,h)=>({h,anchors:0,robust:0,pairFeasible:0,weakPairInfeasible:0,maxFeasibleRows:0,totalFeasibleRows:0,redTau:[0,0,0,0],blueTau:[0,0,0,0],firstPair:null}));
for(let E=1;E<=mask;E++){let h=pc(E);if(h>9)continue;let G=mask^E,row=rows[h];for(let v=0;v<n;v++)if(E&(1<<v)){let P=red[v]&G,Q=G^P,robust=matching(red,P,mr)>=3&&matching(blue,Q,mb)>=3;let candidates=[P],fr=[],fb=[];for(let x=G;x;x&=x-1){let bit=x&-x,p=P^bit;if(!triangle(red,p)&&!triangle(blue,G^p)){candidates.push(p);(P&bit?fr:fb).push(bit)}}
let rp=false,bp=false;for(let i=0;i<candidates.length;i++)for(let j=i;j<candidates.length;j++){let a=candidates[i],b=candidates[j],rr=!edge(red,a&b),bb=!edge(blue,G&~(a|b));rp||=rr;bp||=bb;if((rr||bb)&&row.firstPair===null)row.firstPair={E,v,old:P,a,b,color:rr?"red":"blue"}}
let tr=restricted(red,P,fr),tb=restricted(blue,Q,fb);if(rp!==(tr<=2)||bp!==(tb<=2))throw Error("restricted transversal equivalence");
let pair=rp||bp;if(robust&&pair)throw Error("robust gate counterexample");row.anchors++;row.robust+=+robust;row.pairFeasible+=+pair;row.weakPairInfeasible+=+(!robust&&!pair);row.maxFeasibleRows=Math.max(row.maxFeasibleRows,candidates.length);row.totalFeasibleRows+=candidates.length;row.redTau[tr]++;row.blueTau[tb]++;
}}
return rows.slice(1)}
console.log(JSON.stringify(test(), null, 2));
