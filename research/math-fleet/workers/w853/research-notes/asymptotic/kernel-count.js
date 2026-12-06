"use strict";
function factorial(n){let a=1;for(let j=2;j<=n;j++)a*=j;return a;}
function parts(n,m=2){if(n===0)return [[]];const a=[];for(let k=m;k<=n;k++)for(const r of parts(n-k,k))a.push([k,...r]);return a;}
function reps(t){let i=0;const a=[];for(const l of t){for(let j=0;j<l;j++)a.push(j+1===l?i:i+j+1);i+=l;}return a;}
function cycles(s){const v=Array(s.length).fill(-1),lens=[];for(let i=0;i<v.length;i++)if(v[i]<0){let j=i,n=0;do{v[j]=lens.length;n++;j=s[j];}while(j!==i);lens.push(n);}return [v,lens];}
function classSize(t,n){let d=1;for(let i=0;i<t.length;){let j=i;while(j<t.length&&t[j]===t[i])j++;d*=t[i]**(j-i)*factorial(j-i);i=j;}return factorial(n)/d;}
function classify(l,r,lc,rc,k){
 const total=lc.length+rc.length;
 if(total!==k-1)return null;
 const adj=Array.from({length:total},()=>[]),ed=[];for(let i=0;i<k;i++){const a=l[i],b=lc.length+r[i];ed.push([a,b]);adj[a].push(i);adj[b].push(i);}
 const nodes=adj.map((e,i)=>e.length>2?i:-1).filter(i=>i>=0),used=new Set,loops=[],bridges=[];
 for(const a of nodes)for(const edge of adj[a])if(!used.has(edge)){
  let v=a,e=edge,h=0;for(;;){used.add(e);h++;v=ed[e][0]+ed[e][1]-v;if(adj[v].length!==2)break;e=adj[v][0]===e?adj[v][1]:adj[v][0];}
  (v===a?loops:bridges).push(h);
 }
 if(used.size!==k)return null;loops.sort((a,b)=>a-b);bridges.sort((a,b)=>a-b);
 return (nodes.length===1?"figure":loops.length?"dumbbell":"theta")+"/"+loops.join(",")+"/"+bridges.join(",");
}
function verify(k){
 const fac=factorial(k),table=new Map(),expected=new Map(),types=parts(k).map(t=>[cycles(reps(t)),classSize(t,k)]),p=Array(k).fill(0),seen=Array(k).fill(false);
 function tally(i){if(i===k){const [r,rc]=cycles(p);for(const[[l,lc],mult]of types){const key=classify(l,r,lc,rc,k);if(key)table.set(key,(table.get(key)||0)+mult);}return;}
  for(let j=0;j<k;j++)if(j!==i&&!seen[j]){seen[j]=true;p[i]=j;tally(i+1);seen[j]=false;}
 }tally(0);
 function add(key,v){expected.set(key,(expected.get(key)||0)+v);}
 for(let a=2;a<=k;a+=2)for(let b=2;a+b<=k;b+=2){if(a+b===k&&a<=b)add("figure/"+a+","+b+"/",3*fac/(a===b?2:1));
  if(a+b<k)add("dumbbell/"+[a,b].sort((x,y)=>x-y).join(",")+"/"+(k-a-b),fac);}
 for(let a=1;a<=k;a++)for(let b=1;a+b<k;b++){const c=k-a-b;if(a%2===b%2&&a%2===c%2)add("theta//"+[a,b,c].sort((x,y)=>x-y).join(","),2*fac/3);}
 if(table.size!==expected.size)throw Error("families "+k);for(const[key,v]of expected)if(table.get(key)!==v)throw Error([k,key,v,table.get(key)].join(" "));
 return {edgeDegree:k,distinctKernels:table.size,permutationPairs:[...table.values()].reduce((a,b)=>a+b,0)};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(Array.from({length:7},(_,i)=>verify(i+2)),null,2));
