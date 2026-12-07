function sharpE124(deg,limit=50000){
 const n=12,pc=new Uint8Array(4096);for(let x=1;x<4096;x++)pc[x]=1+pc[x&(x-1)];
 const h=v=>v<6?1:0,f=(v,w)=>(v<6&&w<6&&((v<3)===(w<3)))?1:4,minimum=(v,w)=>v<6&&w<6&&((v<3)!==(w<3))?1:0,maximum=(v,w)=>(v>=6&&w>=6?6:3)+minimum(v,w);
 const six=deg.flatMap((x,v)=>x===6?[v]:[]);if(six.length>=4||six.length===3&&!six.every(v=>v<6&&Math.floor(v/3)===Math.floor(six[0]/3))||six.length===2&&six.some(v=>v<6)&&six.some(v=>v>=6)||six.length===2&&minimum(...six))return {nodes:0,solutions:0};
 const domain=deg.map((d,v)=>{const opts=[];for(let x=0;x<4096;x++){if(x>>v&1||pc[x]+d>11)continue;let weight=d*(d-1)/2;for(let i=0;i<n;i++)if(x>>i&1)weight+=deg[i]-1;if(weight===25-3*h(v))opts.push(x);}return opts;});
 let nodes=0,solutions=0;
 function visit(domains){if(++nodes>limit)throw Error("search limit");if(domains.some(D=>!D.length))return;
 let refresh=true;
 while(refresh){refresh=false;
 for(let v=0;v<n;v++){const next=[];
 for(const x of domains[v]){let minOut=0,maxOut=0,minDef=0,maxDef=0,forcedOut=0,possibleOut=0,ok=true;
 for(let w=0;w<n;w++)if(w!==v){let a=2,b=-1,low=9,high=-1;for(const y of domains[w]){
 const inW=x>>w&1,outW=y>>v&1;if(inW&&outW)continue;
 const k=pc[x&y]+inW*(deg[w]-1)+outW*(deg[v]-1)-f(v,w);
 if(k<minimum(v,w)||k>maximum(v,w)||deg[v]===6&&k!==outW||deg[w]===6&&k!==inW)continue;
 a=Math.min(a,outW);b=Math.max(b,outW);low=Math.min(low,k);high=Math.max(high,k);
 if(a===0&&b===1&&low===minimum(v,w)&&high===maximum(v,w))break;
 }if(b<0){ok=false;break;}minOut+=a;maxOut+=b;minDef+=low;maxDef+=high;if(a)forcedOut|=1<<w;if(b)possibleOut|=1<<w;
 }
 if(!ok||minOut>deg[v]||maxOut<deg[v]||minDef>6||maxDef<6)continue;
 const own=v<3?7:v<6?56:0;if(pc[own&forcedOut]>1||pc[possibleOut&~own]+Math.min(1,pc[possibleOut&own])<deg[v])continue;
 next.push(x);
 }if(!next.length)return;if(next.length!==domains[v].length){domains[v]=next;refresh=true;}
 }}
 let k=-1;for(let v=0;v<n;v++)if(domains[v].length>1&&(k<0||domains[v].length<domains[k].length))k=v;
 if(k>=0){for(const val of domains[k]){const c=domains.slice();c[k]=[val];visit(c);}return;}
 const R=deg.map((_,u)=>domains.reduce((m,a,j)=>m|((a[0]>>u&1)<<j),0));
 const O=new Set();for(let t=0;t<4096;t++)if(pc[t]===3){let fork=false;for(let u=0;u<n;u++)if(t>>u&1){const p=t^(1<<u);if((R[u]&p)===p)fork=true;}if(t===7||t===56){if(fork)return;}else if(!fork)O.add(t);}
 if(O.size!==124)return;
 for(let t=0;t<4096;t++)if(pc[t]===4){let c=0;for(let p=t;p;p&=p-1)c+=O.has(t^(p&-p));if(c===4)return;}
 solutions++;
 }visit(domain);return {nodes,solutions};
}
function sharpCases(){const hists=[];
 function h(k,n,F,a){if(k===6){if(F+15*n===94&&n<=3)hists.push(a.concat(n));return;}for(let r=0;r<=n;r++)h(k+1,n-r,F+k*(k-1)/2*r,a.concat(r));}h(1,12,0,[0]);
 const results=[];
 for(const H of hists){const degrees=[];H.forEach((count,d)=>{for(let k=0;k<count;k++)degrees.push(d);});const seen=new Set(),rows=[];const choose=(left,k,c,cb)=>{if(c.length===k){cb(c,left);return;}const touched=new Set();for(let j=0;j<left.length;j++){const x=left[j];if(touched.has(x)||c.length&&x<c.at(-1))continue;touched.add(x);choose(left.filter((_,i)=>i!==j),k,c.concat(x),cb);}};
 choose(degrees,3,[],(A,R)=>choose(R,3,[],(B,I)=>{if(A.join("")>B.join(""))return;const d=A.concat(B,I),key=d.join("");if(!seen.has(key)){seen.add(key);rows.push(d);}}));results.push({H,rows});
 }return results;
}
module.exports={sharpE124,sharpCases};
