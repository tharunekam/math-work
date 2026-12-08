// Exact finite replay of simultaneous cyclic heavy-root edits.
function run(){
 let cases=0,cutChecks=0,edgeChecks=0,addedCases=0,extraInside=0,deletedCases=0,finiteChecks=0;
 function vectors(n,s,f){const a=[];function rec(i,left){if(i===n-1){a.push(left);f(a);a.pop();return}for(let j=0;j<=left;j++){a.push(j);rec(i+1,left-j);a.pop()}}rec(0,s)}
 function starts(a,m){const q=a.length,js=[];for(let j=0;j<q;j++){let s=0,ok=true;for(let i=0;i<m;i++){s+=a[(j+i)%q];if(s<i+2){ok=false;break}}if(ok)js.push(j)}return js}
 function edit(a,m){const q=a.length;for(let j=0;j<q;j++)if(a[j]===m){for(let d=1;d<=q-1;d++)if(a[(j+d)%q]===1){if(d<=m-2)return 1;if(d===m)return -1}}return 0}
 function bin(n,k){if(k<0||k>n)return 0n;let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b}
 for(let r=5;r<=8;r++){const m=r-1;for(let k=r+1;k<=Math.min(r+4,11);k++){const q=k-1;
 vectors(q,k,a=>{cases++;let cut=-1;for(let j=0;j<q;j++){let s=0,ok=true;for(let d=0;d<q;d++){s+=a[(j+d)%q];if(s<d+2){ok=false;break}}if(ok){if(cut>=0)throw Error("nonunique cut");cut=j}}if(cut<0)throw Error("no cut");cutChecks++;
 let newMissing=false;const e=Array(q).fill(0);
 function sub(i,left){if(newMissing)return;if(i===q){if(left)return;edgeChecks++;let old=starts(e,m).length>0,ed=edit(e,m);if(ed===1&&!old||ed===-1&&old)throw Error("bad edit");if((old&&ed!==1)||ed===-1)newMissing=true;return}for(let v=Math.max(0,left-a.slice(i+1).reduce((x,y)=>x+y,0));v<=Math.min(a[i],left);v++){e[i]=v;sub(i+1,left-v);if(newMissing)return}}
 sub(0,r);if(!newMissing)throw Error("clique "+JSON.stringify({r,k,a}));
 const f=Array(q).fill(0);let left=r;for(let d=0;d<m;d++){const j=(cut+d)%q;f[j]=Math.min(left,a[j]);left-=f[j]}if(left||!starts(f,m).includes(cut))throw Error("bad cut edge");
 if(edit(f,m)===1){addedCases++;let extra=-1;for(let d=0;d<m;d++){let j=(cut+d)%q;if(a[j]>f[j]){extra=j;break}}if(extra>=0){extraInside++;let g=f.slice();if(extra===cut){g.fill(0);g[cut]=r}else{g[cut]--;g[extra]++}if(!starts(g,m).length||edit(g,m)===1||g.some((v,i)=>v>a[i]))throw Error("bad extra proof")}else{deletedCases++;let g=Array(q).fill(0);g[cut]=m;g[(cut+m)%q]=1;if(edit(g,m)!==-1||starts(g,m).length||g.some((v,i)=>v>a[i]))throw Error("bad deletion proof")}}
 });
 for(const L of [1,2,3,4,5,8]){let add=0n,del=0n;vectors(q,r,a=>{let ed=edit(a,m);if(!ed)return;let ways=a.reduce((p,v)=>p*bin(L,v),1n);if(ed===1)add+=ways;else del+=ways});if(add!==BigInt(q*(m-2)*L)*bin(L,m)||del!==BigInt(q*L)*bin(L,m))throw Error("count mismatch");finiteChecks++}
 }}
 return {cases,cutChecks,edgeChecks,addedCases,extraInside,deletedCases,finiteChecks}
}
console.log(JSON.stringify(run(),null,2));
