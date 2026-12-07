export const coordinateSearch = function searchContact(input, options = {}) {
  const {S,X,Y,opts,nocolor=false}=input;
  const n=opts.length, nx=X.nodes.length, all=(1n<<BigInt(S+1))-1n;
  const ED=X.ends.map(([a,b],i)=>[a,b,Y.ends[i][0]+nx,Y.ends[i][1]+nx]);
  const choices=opts.map(g=>g.flatMap(k=>[[k,k,k+1],[k,k+1,k]]));const bits=opts.map(g=>(1n<<BigInt(2*g.length))-1n);
  const coords=Array(nx+Y.nodes.length).fill(all);for(const [G,off] of [[X,0],[Y,nx]]){coords[off+G.bottom]=1n;coords[off+G.top]=1n<<BigInt(S);}
  let states=0,rounds=0,areaPrunes=0,hallPrunes=0,zeroDomains=0,complete=0,geometric=0,capped=false;
  const layouts=new Map(),limit=options.limit??100000,capAnswers=options.capAnswers??Infinity;
  if (!(capAnswers>0)) throw Error('capAnswers must be positive');
  function count(z){let n=0;while(z){z&=z-1n;n++;}return n;}
  function nth(z){return z.toString(2).length-1;}
  function walk(c,v){if(capped||layouts.size>=capAnswers)return;if(++states>limit){capped=true;return;}
    let changed=true;
    while(changed){rounds++;changed=false;const fixed=new Map();
      for(let i=0;i<n;i++){let lb=0n;for(let m=v[i];m;m&=m-1n){const g=choices[i][nth(m&-m)][0];lb|=1n<<BigInt(g);}
        if(lb&&(lb&(lb-1n))===0n){if(fixed.has(lb)&&!options.repeated){zeroDomains++;return;}fixed.set(lb,i);}}
      let minArea=0,maxArea=0;
      for(let i=0;i<n;i++){
        const [a,b,p,q]=ED[i],r=[0n,0n,0n,0n];let active=0n,lo=Infinity,hi=0;
        for(let m=v[i];m;m&=m-1n){const bit=m&-m, j=nth(bit),[k,w,h]=choices[i][j];if(!options.repeated && (fixed.get(1n<<BigInt(k))??i)!==i)continue;
          const xs=c[a]&(c[b]>>BigInt(w)),ys=c[p]&(c[q]>>BigInt(h));if(!xs||!ys)continue;
          r[0]|=xs;r[1]|=xs<<BigInt(w);r[2]|=ys;r[3]|=ys<<BigInt(h);
          active|=bit;lo=Math.min(lo,k*(k+1));hi=Math.max(hi,k*(k+1));}
        if(!active){zeroDomains++;return;}minArea+=lo;maxArea+=hi;
        if(active!==v[i]){v[i]=active;changed=true;}
        for(let h=0;h<4;h++){let id=ED[i][h];if(c[id]!==r[h]){c[id]=r[h];changed=true;}}
      }
      if(minArea>S*S||maxArea<S*S){areaPrunes++;return;}
    }
    if(!options.repeated){const domains=choices.map((g,i)=>[...new Set(g.filter((q,j)=>v[i]&(1n<<BigInt(j))).map(q=>q[0]))]);const sorted=domains.map((_,i)=>i).sort((a,b)=>domains[a].length-domains[b].length);const placed=new Map();
      for(const i of sorted){const seen=new Set();function add(j){for(const k of domains[j])if(!seen.has(k)){seen.add(k);if(!placed.has(k)||add(placed.get(k))){placed.set(k,j);return true;}}return false;}if(!add(i)){hallPrunes++;return;}}}
    let best=Infinity, which=-1, tile=false;const degree=new Int16Array(c.length);for(const r of ED)for(const x of r)degree[x]++;
    for(let i=0;i<c.length;i++){if(!(c[i]&(c[i]-1n)))continue;const score=count(c[i])/(1+degree[i]*.15);if(score<best){best=score;which=i;tile=false;}}
    for(let i=0;i<n;i++){if(!(v[i]&(v[i]-1n)))continue;const score=count(v[i]);if(score<best){best=score;which=i;tile=true;}}
    if(which===-1){complete++;const board=ED.map(([a,b,p,q],i)=>[choices[i][nth(v[i])][0],nth(c[a]),nth(c[p]),nth(c[b])-nth(c[a]),nth(c[q])-nth(c[p])]);
      if(board.reduce((a,q)=>a+q[3]*q[4],0)!==S*S)return;
      for(let i=0;i<n;i++)for(let j=0;j<i;j++){const A=board[i],B=board[j];if(A[1]<B[1]+B[3]&&B[1]<A[1]+A[3]&&A[2]<B[2]+B[4]&&B[2]<A[2]+A[4])return;}
      geometric++;const key=board.map(q=>q[0]).sort((a,b)=>a-b).join(',');if(!layouts.has(key))layouts.set(key,board);return;}
    for(let m=tile?v[which]:c[which];m&&!capped&&layouts.size<capAnswers;m&=m-1n){const bit=m&-m,cc=c.slice(),vv=v.slice();if(tile)vv[which]=bit;else cc[which]=bit;walk(cc,vv);}
  }
  walk(coords,bits);return{states,rounds,areaPrunes,hallPrunes,zeroDomains,complete,geometric,capped,answerLimited:layouts.size>=capAnswers,layouts:[...layouts.values()]};
};
