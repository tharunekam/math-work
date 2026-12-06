"use strict";
function gridTreeStates(H,K,cap=1e6){
 const n=9,N=1<<9,states=new Array(N),integers=new Array(N).fill(0),gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r;}return a;};
 const marks=new Map;function letter(w,l){const k=Math.min(l,Math.floor(H/w)+1);if(k<2)return '';const tag=w+','+k;let id=marks.get(tag);if(!id){id=marks.size+1;if(id>65535)throw Error('alphabet overflow');marks.set(tag,id);}return String.fromCharCode(id);}
 function trans(a,b,w,v,l){let bits=(a+b+letter(w,l/w)+letter(v,l/v)).split('');bits.sort();return bits.join('');}
 for(let mask=1;mask<N;mask++){let out=new Map;
 if(!(mask&(mask-1))){let w=Math.log2(mask)+1;out.set(w+':',{w,s:'',left:0,right:0,tree:w});integers[mask]=1;}
 else{let low=mask&-mask;for(let u=(mask-1)&mask;u;u=(u-1)&mask){let v=mask^u;if(!v||!(u&low))continue;
 for(let x of states[u])for(let y of states[v]){let l=x.w/gcd(x.w,y.w)*y.w,w=2*l;if(K%w||mask!==N-1&&2*w>K||mask===N-1&&w!==K)continue;let s=trans(x.s,y.s,x.w,y.w,l),key=w+':'+s;if(!out.has(key))out.set(key,{w,s,tree:[x.tree,y.tree]});}integers[mask]+=integers[u]*integers[v];}}
 states[mask]=[...out.values()]; if(out.size>cap)throw Error('tree state cap '+mask+' '+out.size);}
 return{all:states[N-1],total:states.reduce((a,v)=>a+(v?.length||0),0),raw:integers[N-1]};
}
function fullFactors(tree){
 const g=(a,b)=>{while(b){let r=a%b;a=b;b=r;}return a;},out=[];function walk(t){if(typeof t==='number')return t;let a=walk(t[0]),b=walk(t[1]),l=a/g(a,b)*b;if(l>a)out.push([a,l/a]);if(l>b)out.push([b,l/b]);return 2*l;}const K=walk(tree);return {K,blocks:out.sort((v,w)=>v[0]-w[0]||v[1]-w[1])};
}function mergePlan(tree){
 const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r;}return a;},blocks=[];
 function recur(t){if(typeof t==='number')return{w:t};let left=recur(t[0]),right=recur(t[1]),L=left.w/gcd(left.w,right.w)*right.w;
 function side(k){const len=L/k.w;if(len===1)return -1;const id=blocks.length;blocks.push([k.w,len]);return id;}
 return{w:2*L,L,left,right,li:side(left),ri:side(right)};}
 const root=recur(tree);return{root,blocks};}
function lifting(tree,blocks,cut){
 const plan=mergePlan(tree),rows=Array(9);
 if(blocks.length!==plan.blocks.length)throw Error('block list length');
 function expand(t,sign){if(!t.left){rows[t.w-1]=Array.from({length:Math.floor(cut/t.w)},(_,j)=>sign(j+1)>0?'+':'-').join('');return;}
 function side(ch,id,isLeft){const m=t.L/ch.w,A=id<0?'':blocks[id];if(A.length<Math.min(m-1,Math.floor(cut/ch.w)))throw Error('short block');
 const childSign=j=>{const d=j%m,q=Math.floor(j/m),a=d===0?1:A[d-1]==='+'?1:-1;return a*(isLeft?(q%2?-1:1):sign(Math.floor(q/2)));};expand(ch,childSign);}
 side(t.left,t.li,true);side(t.right,t.ri,false);}
 expand(plan.root,()=>1);return rows;}
function blockCoefficients(weights,words,H){
 let a=Array(H+1).fill(0n);a[0]=1n;for(let j=0;j<weights.length;j++){let b=a.slice(),[w,l]=weights[j];for(let k=1;k<l&&k*w<=H;k++){if(!'+-'.includes(words[j][k-1])||words[j][k-1]===undefined)throw Error('non-sign');let sg=words[j][k-1]==='+'?1n:-1n;for(let n=k*w;n<=H;n++)b[n]+=sg*a[n-k*w];}a=b;}return a;}
function compareLift(tree,blocks,H){const plan=mergePlan(tree),p=blockCoefficients(plan.blocks,blocks,H),rows=lifting(tree,blocks,H),q=blockCoefficients(rows.map((s,i)=>[i+1,s.length+1]),rows,H);for(let i=0;i<=H;i++){let v=0n;for(let j=i;j>=0;j-=plan.root.w)v+=p[j];if(v!==q[i])throw Error('lifting mismatch at degree '+i);}return{rows,p};}
function fastGeoBlock(q,w,l,s,H){
 const z=new Float64Array(H+1);const tail=l%2===0||s===1?1:-1;for(let n=0;n<=H;n++){z[n]=q[n]+(n>=w?s*z[n-w]:0)-(n>=w*l?tail*q[n-w*l]:0);if(!Number.isSafeInteger(z[n]))throw Error('overflow');}return z;
}
function hostFromQ(q,bs,H,budget=5000){
 const [w,l]=bs,raw=new Int8Array(Math.min(l,Math.floor(H/w)+1));raw[0]=1;let nodes=0,last=0,answer=null;
 function walk(n){if(++nodes>budget)return false;if(n>H){answer=Array.from(raw,x=>x>0?'+':'-').join('');return true;}let v=q[n];for(let j=1;j*w<n&&j<raw.length;j++)v+=raw[j]*q[n-j*w];last=Math.max(last,n-1);
 if(n%w||n/w>=l)return Math.abs(v)<=1&&walk(n+1);
 for(let s of [1,-1])if(Math.abs(v+s)<=1){raw[n/w]=s;if(walk(n+1))return true;if(nodes>budget)break;}return false;}
 const ok=walk(1);return{ok,nodes,last,answer};
}
function phaseDFS(blocks,host,H,budget,emit){
 const input=blocks.map(([w,k],i)=>[w,k,i]).filter(a=>a[2]!==host&&a[0]<=H).sort((a,b)=>a[0]-b[0]),z=new Float64Array(H+1);z[0]=1;let trials=0,last=0,pending=0,yes=0,early=0;let calls=0;
 function visit(i,q,phase){calls++;const stop=i===input.length?H:input[i][0]-1;if(stop){const g=hostFromQ(q,blocks[host],stop,budget);last=Math.max(last,g.last);if(!g.ok){if(g.nodes>budget)pending++;else early++;return;}if(i===input.length){trials++;yes++;emit(phase,g.answer);return;}}
 const [w,len,p]=input[i];for(let s of [1,-1])visit(i+1,fastGeoBlock(q,w,len,s,H),s<0?phase|(1<<p):phase);}
 visit(0,z,0);return{trials,yes,last,pending,early,calls};
}
if(require.main===module){const cap=Number(process.argv[2]||63), r=gridTreeStates(cap,10080),all=gridTreeStates(10080,10080), c136=gridTreeStates(136,10080);let max=0,pending=0,yes=0;for(const tree of r.all){const b=fullFactors(tree.tree).blocks,u=phaseDFS(b,0,cap,8000,()=>{});max=Math.max(max,u.last);pending+=u.pending;yes+=u.yes;}const sample=all.all[0].tree,plan=mergePlan(sample);let seed=1234;const h=200,wr=plan.blocks.map(([w,l])=>Array.from({length:Math.min(l-1,Math.floor(h/w))},()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>31?'+':'-';}).join(''));compareLift(sample,wr,h);console.log(JSON.stringify({rawShapeCount:all.raw,fullFamilies:all.all.length,degree136Families:c136.all.length,scanHorizon:cap,atScanHorizon:r.all.length,maxCompatibleThrough:max,pending,positiveCount:yes,constructionCheckThrough:h}));}
module.exports={gridTreeStates,fullFactors,mergePlan,lifting,blockCoefficients,compareLift,phaseDFS};
