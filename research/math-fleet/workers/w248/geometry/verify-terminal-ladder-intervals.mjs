// A mask 0,1,2,3 is the empty, first, second or double ladder column.
const runDeficiency=function(mask){const n=mask.length,pc=x=>(x&1)+((x>>1)&1);if(mask.every(Boolean))return 2*mask.filter(x=>x===3).length;const cut=mask.findIndex(x=>x===0),A=Array.from({length:n},(_,i)=>mask[(cut+1+i)%n]),R=[];for(let i=0;i<n;){if(!A[i]){i++;continue}const s=i;let doubles=0;while(i<n&&A[i]){if(A[i]===3)doubles++;i++}R.push({s,t:i-1,w:2*doubles-pc(A[s])-pc(A[i-1])})}if(R.length===0)return 0;const bonus=(i,j)=>{const last=R[i],cur=R[j];if((cur.s-last.t+n)%n!==2)return 0;return pc(A[last.t]&A[cur.s])};let best=0;for(const first of [0,1]){let no=first?-Infinity:0,yes=first?R[0].w:-Infinity;for(let i=1;i<R.length;i++){const nextNo=Math.max(no,yes),nextYes=R[i].w+Math.max(no,yes+bonus(i-1,i));no=nextNo;yes=nextYes}best=Math.max(best,no,yes+(first?bonus(R.length-1,0):0))}return best};
const bruteDeficiency=function(A){const n=A.length,pc=x=>(x&1)+((x>>1)&1);let result=0;const X=new Uint8Array(n);function dfs(i){if(i===n){let s=0;for(let j=0;j<n;j++)s+=X[j]?(X[j]===3?2:0):-pc(X[(j+n-1)%n]|X[(j+1)%n]);result=Math.max(result,s);return}for(let z=0;z<=3;z++)if((A[i]&z)===z){X[i]=z;dfs(i+1)}}dfs(0);return result};
let count=0;
for(const n of [3,4,5,6])for(let q=0;q<4**n;q++){
  const mask=Array.from({length:n},(_,i)=>(q>>(2*i))&3);
  if(runDeficiency(mask)!==bruteDeficiency(mask))throw Error("run formula "+mask.join());
  count++;
}
const distinct=[1,3,3,1,0,0,1,3,3,1,0,0];
if(runDeficiency(distinct)!==4||bruteDeficiency(distinct)!==4)throw Error("disjoint positive chains");
console.log("Exact run formula agrees on all "+count+" labeled cyclic support masks, with every possible subset tested.");
