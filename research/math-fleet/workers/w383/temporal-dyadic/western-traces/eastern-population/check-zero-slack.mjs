#!/usr/bin/env node
// LSB of the state is the first site east of the center.
// Every zero-slack path in one component projects to a path in its one-bit lift.
const P = [4,1,6,1,2,0,6,3,6,2,4,5,2,0,2,4,4,3,3,1,2,0,2,4,4,4,6,3,6,0,2,2,4,1,5,1,2,0,4,5,4,2,4,3,4,0,2,2,4,3,3,1,2,0,2,4,2,4,6,3,6,0,2,2];
function bound(P,w,states,levels){
 const N=1n<<BigInt(w),mask=N-1n,inds=new Map(states.map((s,i)=>[s,i])),adj=states.map(s=>{let a=[];for(let b=0;b<2;b++)for(let e=0;e<2;e++){let y=(((s<<1n)|BigInt(b))^(s|(s>>1n)|(BigInt(e)<<BigInt(w-1))))&mask,j=inds.get(y);if(j!==undefined && Number((s>>1n)&1n)+P[Number(y&63n)]===6*b+P[Number(s&63n)])a.push([j,b]);}return a;});
 const n=states.length,index=new Int32Array(n).fill(-1),low=new Int32Array(n),on=new Uint8Array(n),ids=new Int32Array(n).fill(-1),st=[],parts=[];let pt=0;
 for(let r=0;r<n;r++)if(index[r]<0){let path=[r],ii=[0];index[r]=low[r]=pt++;st.push(r);on[r]=1;while(path.length){let p=path.length-1,u=path[p],j=ii[p]++;if(j<adj[u].length){let y=adj[u][j][0];if(index[y]<0){path.push(y);ii.push(0);st.push(y);on[y]=1;index[y]=low[y]=pt++;}else if(on[y])low[u]=Math.min(low[u],index[y]);}else{if(index[u]===low[u]){let v,part=[];do{v=st.pop();on[v]=0;ids[v]=parts.length;part.push(v);}while(v!==u);parts.push(part);}path.pop();ii.pop();if(path.length)low[path[path.length-1]]=Math.min(low[path[path.length-1]],low[u]);}}}
 let dp=parts.map(_=>0), positives=0, pc=0;
 for(let k=0;k<parts.length;k++){let component=parts[k],pos=false,after=0;
 for(let u of component)for(let[v,b]of adj[u]){if(ids[v]===k){if(b)pos=true;}else{if(ids[v]>k)throw Error('condensation order');after=Math.max(after,b+dp[ids[v]]);}}
 let intern=0;if(pos){positives++;pc+=component.length;if(w>=28)throw Error('unexpected positive cycle at terminal width');intern=bound(P,w+1,component.flatMap(u=>[states[u],states[u]+N]),levels);}
 dp[k]=intern+after;}
 let ans=Math.max(0,...dp);(levels[w]??=[]).push([n,parts.length,positives,pc,ans]);return ans;
}
const stats = {};
const result = bound(P,6,Array.from({length:64},(_,i)=>BigInt(i)),stats);
if (result !== 97) throw new Error("unexpected longest path bound");
console.log(JSON.stringify({zeroSlackBlackTicks:result,centerCoefficient:[6*(result+1)-1,result+1],endpointNumerator:6*(result+1)+result,widths:stats},null,2));
