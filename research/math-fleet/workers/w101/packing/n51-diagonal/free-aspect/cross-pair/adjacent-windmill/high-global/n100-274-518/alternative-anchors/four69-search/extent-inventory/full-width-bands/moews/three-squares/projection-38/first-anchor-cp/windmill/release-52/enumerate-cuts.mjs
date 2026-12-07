export function rootCuts(board,side,missing) {
 const n=board.length,grid=new Int16Array(side*side).fill(-1);
 for(let i=0;i<n;i++){const [_,x,y,w,h]=board[i];for(let r=y;r<y+h;r++)grid.fill(i,x+r*side,x+w+r*side);}
 const labels=board.map(t=>t[0]).concat(missing),cuts=[];
 function areaSet(labels,A){let s=new Uint8Array(A+1);s[0]=1;for(const k of labels){let a=k*(k+1);for(let i=A;i>=a;i--)s[i]|=s[i-a];}return !!s[A];}
 for(let i=0;i<grid.length;i++)if(grid[i]===-1){
  grid[i]=-2;let q=[i],bd=new Set(),lo=side,hi=0,bot=side,top=0;
  for(let t=0;t<q.length;t++){let u=q[t],x=u%side,y=Math.floor(u/side);lo=Math.min(lo,x);hi=Math.max(hi,x+1);bot=Math.min(bot,y);top=Math.max(top,y+1);const around=[];if(x)around.push(u-1);if(x+1<side)around.push(u+1);if(y)around.push(u-side);if(y+1<side)around.push(u+side);
   for(const v of around){if(grid[v]===-1){grid[v]=-2;q.push(v)}else if(grid[v]>=0)bd.add(grid[v]);}
  }
  let A=q.length,W=hi-lo,H=top-bot,eligible=labels.filter(k=>k*(k+1)<=A&&Math.min(W,H)>=k&&Math.max(W,H)>k);
  if(eligible.includes(missing)&&missing*(missing+1)===A)continue;
  if(areaSet(eligible,A))for(let j=0;j<n;j++)if(eligible.includes(labels[j]))bd.add(j);
  cuts.push({A,W,H,bound:[...bd].sort((a,b)=>a-b)});
 }
 return cuts;
}
export function enumerateReleaseSets(n,cuts,k,callback) {
 const B=Array.from({length:n},(_,i)=>1n<<BigInt(i)),whole=(1n<<BigInt(n))-1n,cutMasks=cuts.map(z=>z.bound.reduce((a,j)=>a|B[j],0n));let configs=0,branches=0;
 function visit(yes,no,count,still){
  branches++;if(count>k)return;let best=null,remaining=n+1,unsat=[];
  for(const c of still){if(yes&c)continue;let active=c&~no,ids=0;if(active===0n)return;for(let t=active;t;t&=t-1n)ids++;if(ids<remaining){remaining=ids;best=active;}unsat.push(c);}
  if(best===null){
    const free=[];for(let j=0;j<n;j++)if(!(B[j]&(yes|no)))free.push(j);
    function subsets(idx,left,s){if(!left){configs++;callback(s);return;}for(let j=idx;j<=free.length-left;j++)subsets(j+1,left-1,s|B[free[j]]);}
    subsets(0,k-count,yes);return;
  }
  if(count===k)return;
  let prev=0n;for(let t=best;t;t&=t-1n){let bit=t&-t;visit(yes|bit,no|prev,count+1,unsat);prev|=bit;}
 }
 visit(0n,0n,0,cutMasks);return{configs,branches};
}
