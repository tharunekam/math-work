"use strict";

// A word contains the signs of its positive indices, with constant coefficient one.
function product(words, horizon, omit = -1) {
  let coefficients = Array(horizon + 1).fill(0);
  coefficients[0] = 1;
  for (let i = 0; i < words.length; ++i) {
    if (i === omit) continue;
    const next = coefficients.slice(), weight = i + 1;
    for (let j = 1; j <= words[i].length && j * weight <= horizon; ++j) {
      const sign = words[i][j - 1] === "+" ? 1 : -1;
      for (let d = j * weight; d <= horizon; ++d) {
        next[d] += sign * coefficients[d - j * weight];
        if (!Number.isSafeInteger(next[d])) throw Error("integer overflow");
      }
    }
    coefficients = next;
  }
  return coefficients;
}
function checkBigInt(words, horizon) {
  let a = [1n, ...Array(horizon).fill(0n)];
  for (let w = 1; w <= 9; ++w) {
    const b = a.slice();
    if (words[w - 1].length < Math.floor(horizon / w)) throw Error("incomplete row");
    for (let d = w; d <= horizon; d += w) {
      const sign = words[w - 1][d / w - 1];
      if (sign !== "+" && sign !== "-") throw Error("invalid sign");
      for (let k = d; k <= horizon; ++k) b[k] += (sign === "+" ? 1n : -1n) * a[k - d];
    }
    a = b;
  }
  return a.map(v => {
    if (v < -1n || v > 1n) throw Error("nonflat product");
    return Number(v);
  });
}

function hostedSearch(reference,H,radius,opt={}){
 const raw=reference.map((s,i)=>Int8Array.from(s.slice(0,Math.floor(H/(i+1))).padEnd(Math.floor(H/(i+1)),"+"),a=>a==="+"?1:-1)),q=Float64Array.from(product(reference.map((s,i)=>s.slice(0,Math.floor(H/(i+1))).padEnd(Math.floor(H/(i+1)),"+")),H,0));
 const terminal=[],slots=[];for(let d=1;d<=H;d++)for(let w=2;w<=9;w++)if(d%w===0){if(d/w>reference[w-1].length){if(d!==H)throw Error("incomplete reference before terminal");terminal.push(w);}else if(!opt.allowed||opt.allowed(w,d))slots.push({w,d,j:w-1,k:d/w-1});}
 const hint=raw[0],host=new Int8Array(H+1);host[0]=1;let trials=0,nodes=0,win=null,cap=false,best=0,bestAltered=0;const path=[],hist=Array(H+1).fill(0);
 function solve(next,remain,first,front){
  if(win||cap)return;if(++trials>(opt.limit??1e8)){cap=true;return;}
  const levels=remain?Array.from({length:H},()=>[]):null;let local=first-1;
  function dfs(n){nodes++;let v=q[n];for(let j=1;j<n;j++)v+=q[n-j]*host[j];for(let k=0;k<2;k++){const a=k?-hint[n-1]:hint[n-1];let fc=0;
    if(n===H){while(fc<=terminal.length&&Math.abs(v+a-2*fc)>1)fc++;if(fc>terminal.length)continue;}
    else if(Math.abs(v+a)>1)continue;host[n]=a;if(n>local)local=n;
    if(n===H){const rows=raw.map(z=>Array.from(z,v=>v===1?"+":"-").join(""));rows[0]=Array.from(host.slice(1),v=>v===1?"+":"-").join("");for(const w of terminal.slice(0,fc))rows[w-1]=rows[w-1].slice(0,-1)+"-";const coefficients=checkBigInt(rows,H);win={rows,coefficients,edits:path.slice()};return;}
    if(levels)levels[n].push(host.slice(0,n+1));dfs(n+1);if(win)return;
  }}
  for(const prefix of front){host.set(prefix);if(levels)levels[first-1].push(prefix);dfs(first);if(win)return;}
  best=Math.max(best,local);if(path.length)bestAltered=Math.max(bestAltered,local);hist[local]++;
  if(!remain)return;
  const quotients=new Map;for(let j=next;j<slots.length;j++){const s=slots[j],d=s.d;if(d>local+1)break;if(path.length===0&&(d<(opt.minFirst??0)||d>(opt.maxFirst??H)))continue;
   let c=quotients.get(s.w);if(!c){let len=H-d;c=new Float64Array(len+1);c[0]=1;const row=raw[s.j];for(let n=1;n<=len;n++){let v=q[n];for(let e=s.w;e<=n;e+=s.w)v-=row[e/s.w-1]*c[n-e];c[n]=v;}quotients.set(s.w,c);}
   const delta=-2*raw[s.j][s.k];raw[s.j][s.k]*=-1;for(let k=d;k<=H;k++)q[k]+=delta*c[k-d];path.push([s.w,d]);solve(j+1,remain-1,d,levels[d-1]);path.pop();for(let k=d;k<=H;k++)q[k]-=delta*c[k-d];raw[s.j][s.k]*=-1;if(win||cap)break;
  }}
 solve(0,radius,1,[Int8Array.of(1)]);return{win,trials,nodes,best,bestAltered,cap,hist};
}function hostPrefix(Q,H,limit=1e6,save=false,hostHint=null,fresh=0){
 const raw=new Int8Array(H+1);raw[0]=1;let nodes=0,best=0,word=null,flipCount=0;
 function rec(n){if(++nodes>limit)return false;if(n>H){best=H;if(save)word=Array.from(raw.slice(1),v=>v===1?'+':'-').join('');return true;}let v=Q[n];for(let j=1;j<n;j++)v+=Q[n-j]*raw[j];const order=hostHint&&hostHint[n-1]==='-'?-1:1;for(let k=0;k<2;k++){let a=k?-order:order;let j=0;while(Math.abs(v+a-2*j)>1&&j<=(n===H?fresh:0))j++;if(j>(n===H?fresh:0))continue;if(n===H)flipCount=j;raw[n]=a;best=Math.max(best,n);if(rec(n+1))return true;if(nodes>limit)return false;}return false;}
 const ok=rec(1);return{ok,best,nodes,word,flipCount,unfinished:!ok&&nodes>limit};}
function hostNeighborhood(ref,H,radius,opt={}){
 const freshWs=Array.from({length:8},(_,i)=>i+2).filter(w=>H%w===0&&Math.floor(H/w)>ref[w-1].length);const fresh=freshWs.length;if(freshWs.some(w=>Math.floor(H/w)!==ref[w-1].length+1))throw Error("more than one missing sign");
 const caps=opt.caps||Array(9).fill(Infinity),rows=ref.map((s,i)=>s.slice(0,Math.min(caps[i],Math.floor(H/(i+1)))).padEnd(Math.min(caps[i],Math.floor(H/(i+1))),'+')),raw=rows.map(s=>Int8Array.from(s,c=>c==='+'?1:-1));const Q=Int32Array.from(product(rows,H,0)),slots=[];
 for(let d=1;d<=H;d++)for(let w=2;w<=9;w++)if(d%w===0&&d/w<=caps[w-1]&&!(d===H&&freshWs.includes(w)))slots.push({w,i:w-1,k:d/w-1,d});
 let trials=0,hostNodes=0,cut=0,win=null,largest=0,top=[],path=[];
 function walk(q,next,remainder){if(win||++trials>(opt.budget||2e6))return;let u=hostPrefix(q,H,opt.hostBudget||30000,false,rows[0],fresh);hostNodes+=u.nodes;if(u.unfinished)cut++;
 if(u.ok){let v=hostPrefix(q,H,opt.hostBudget||30000,true,rows[0],fresh),vrows=raw.map(a=>Array.from(a,x=>x===1?'+':'-').join(''));vrows[0]=v.word;for(const w of freshWs.slice(0,v.flipCount))vrows[w-1]=vrows[w-1].slice(0,-1)+"-";let co=checkBigInt(vrows,H);if(co.some(x=>Math.abs(x)>1))throw Error('host witness discrepancy');win={rows:vrows,coefficients:co,edits:[...path]};return;}
 if(path.length&&(u.best>largest||u.best===largest&&top.length<18)){if(u.best>largest){largest=u.best;top=[];}top.push([...path]);}
 if(!remainder)return;let co=new Map,max=u.unfinished?H:u.best+1;
 for(let j=next;j<slots.length;j++){let a=slots[j];if(a.d>max)break;if(!path.length&&(a.d<(opt.minFirst||0)||a.d>(opt.maxFirst||H)))continue;
 let c=co.get(a.i);if(!c){let range=H-a.d,c0=new Int32Array(range+1),w=a.w,row=raw[a.i];c0[0]=1;for(let n=1;n<=range;n++){let v=q[n];for(let s=w;s<=n&&s/w<=row.length;s+=w)v-=row[s/w-1]*c0[n-s];c0[n]=v;}c=c0;co.set(a.i,c);}
 const change=-2*raw[a.i][a.k];raw[a.i][a.k]*=-1;for(let k=a.d;k<=H;k++)q[k]+=change*c[k-a.d];path.push([a.w,a.d]);walk(q,j+1,remainder-1);path.pop();for(let k=a.d;k<=H;k++)q[k]-=change*c[k-a.d];raw[a.i][a.k]*=-1;if(win||trials>(opt.budget||2e6))break;
 }}
 walk(Q,0,radius);return{win,trials,hostNodes,cut,largest,top,exhausted:!win&&trials<=(opt.budget||2e6)&&!cut};}

function pairReplacements(rows,a,b,h,opt={}){
 const gcd=(x,y)=>y?gcd(y,x%y):x,l=a/gcd(a,b)*b,K=Math.floor(h/l);
 const F=Array.from({length:Math.floor(h/a)+1},(_,j)=>j===0?1:rows[a-1][j-1]==="+"?1:-1);
 const G=Array.from({length:Math.floor(h/b)+1},(_,j)=>j===0?1:rows[b-1][j-1]==="+"?1:-1),ua=Array(K+1).fill(0),ub=Array(K+1).fill(0),A=F.slice(),B=G.slice();ua[0]=ub[0]=1;
 const wa=l/a,wb=l/b,firstMax=opt.firstMax??h,results=[];let visits=0,pending=false;
 function loop(k,first){if(++visits>(opt.limit??100000)){pending=true;return;}if(k>K){if(first){const r=rows.slice();r[a-1]=A.slice(1).map(n=>n===1?"+":"-").join("");r[b-1]=B.slice(1).map(n=>n===1?"+":"-").join("");results.push({rows:r,first,pair:[a,b]});}return;}
    let inv=0,at=0;for(let j=1;j<k;j++)inv+=ua[j]*ub[k-j];for(let j=0;j<k;j++)at+=ua[j]*F[(k-j)*wa];for(let sig of [1,-1]){let x=sig-at,ff=first||((x!==0)?k*l:0);if(ff>firstMax)continue;ua[k]=x;ub[k]=-x-inv;let ok=true;
       for(let i=k*wa;i<Math.min(F.length,(k+1)*wa);i++){let v=0;for(let j=0;j<=k;j++)v+=ua[j]*F[i-j*wa];if(Math.abs(v)!==1){ok=false;break;}A[i]=v;}
       if(!ok)continue;for(let i=k*wb;i<Math.min(G.length,(k+1)*wb);i++){let v=0;for(let j=0;j<=k;j++)v+=ub[j]*G[i-j*wb];if(Math.abs(v)!==1){ok=false;break;}B[i]=v;}
       if(ok)loop(k+1,ff);if(pending)return;}
 }
 loop(1,0);return{results,visits,pending};
}
function extensionValue(rows,h){const horizon=h+1,t=product(rows,horizon),avail=Array.from({length:9},(_,i)=>i+1).filter(w=>horizon%w===0);
 let signs=null;for(let m=0;m<1<<avail.length;m++){let total=t[horizon];for(let j=0;j<avail.length;j++)total+=m>>j&1?1:-1;if(Math.abs(total)<=1){signs=m;break;}}
 if(signs===null)return{v:t[horizon],win:null};const r=rows.slice();avail.forEach((w,j)=>r[w-1]+=signs>>j&1?"+":"-");return{v:t[horizon],win:{rows:r,coefficients:checkBigInt(r,horizon)}};
}
function pairScan(rows,h,firstMax=h){
 const starts=product(rows,h),height=starts.length-1,candidates=[],v=extensionValue(rows,h).v,counts=[];let first=h;for(let a=1;a<=8;a++)for(let b=a+1;b<=9;b++){
 let f=pairReplacements(rows,a,b,h,{firstMax});if(f.pending)throw Error("pair decomposition limit");let min=1e9,max=-1e9;
 for(let g of f.results){first=Math.min(first,g.first);const g0=product(g.rows,h+1);for(let d=0;d<=h;d++)if(g0[d]!==starts[d])throw Error("pair mismatch");let ch=g0[h+1]-v;min=Math.min(min,ch);max=Math.max(max,ch);candidates.push({...g,del:ch});}if(f.results.length)counts.push([a,b,f.results.length,min,max]);}return{counts,candidates,v,first};}

function factorOrbit(seed,h,cap=4000,rngseed=0){
 let start=seed.map((s,j)=>s.slice(0,Math.floor(h/(j+1))));const seen=new Set([start.join("|")]),queue=[start],mask=new Set;const order=Array.from({length:36},(_,i)=>i);
 let r=rngseed;const rand=()=>{r=(Math.imul(r,1664525)+1013904223)>>>0;return r/4294967296;};let edges=0;
 const edgeset=[];for(let a=1;a<9;a++)for(let b=a+1;b<=9;b++)edgeset.push([a,b]);
 for(let head=0;head<queue.length;head++){
 let rows=queue[head];for(let i=order.length-1;i>0;i--){let j=Math.floor(rand()*(i+1));[order[i],order[j]]=[order[j],order[i]];}
 for(const n of order){let [a,b]=edgeset[n],o=pairReplacements(rows,a,b,h);if(o.pending)throw Error("factorization cap");for(let q of o.results){edges++;let id=q.rows.join("|");if(seen.has(id))continue;seen.add(id);queue.push(q.rows);if(queue.length>=cap)return{queue,edges,closed:false};}}
 }return{queue,edges,closed:true};
}
if(require.main===module){
 const fs=require("node:fs"), input=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).rows, radius=Number(process.argv[3]||7);
 const intervals=radius===7?[[2,6],[7,10],[11,20],[21,39],[40,68],[69,135]]:[[2,135]];
 let trials=0,nodes=0;for(const [minFirst,maxFirst] of intervals){
   const q=hostedSearch(input,136,radius,{minFirst,maxFirst});if(q.win||q.cap)throw Error("unexpected extension or skipped assignment");
   console.log(JSON.stringify({radius,minFirst,maxFirst,trials:q.trials,hostSteps:q.nodes,alteredFlatThrough:q.bestAltered}));trials+=q.trials;nodes+=q.nodes;}
 console.log(JSON.stringify({distinctAssignmentsTested:trials-intervals.length+1,hostSteps:nodes}));
 if(radius<=4){const q=hostNeighborhood(input,136,radius,{budget:3000000,hostBudget:300000});if(!q.exhausted||q.win||q.trials!==trials)throw Error("independent scalar replay mismatch");console.log(JSON.stringify({independentTrials:q.trials,independentHostSteps:q.hostNodes}));}
 const z=factorOrbit(input,135,10000,22);if(!z.closed)throw Error("truncated pair component");
 const initial=checkBigInt(input,135),vals=z.queue.map(rows=>{const got=checkBigInt(rows,135);if(initial.some((v,i)=>got[i]!==v))throw Error("component output changed");return extensionValue(rows,135).v;});
 console.log(JSON.stringify({pairComponent:z.queue.length,directedEdges:z.edges,extensionBaseRange:[Math.min(...vals),Math.max(...vals)]}));
}
