import {rightBlocked} from '../supports/right-capacity.mjs';

/** Exact integer dual witnesses for the relaxation by physical arithmetic-progression capacities. */
export function fractionalRight(seed,available,caps,requiredRight=0n) {
  const left=BigInt(seed),known=left|(requiredRight<<45n),sites=Array.from({length:45},(_,i)=>i).filter(i=>available>>BigInt(i)&1n);
  const ix=new Map(sites.map((i,j)=>[i+45,j]));
  const choices=new Map();
  function add(support,b,start,step,length) {
    if(!support)return;
    const old=choices.get(support);
    if(!old||b<old.b)choices.set(support,{support,b,start,step,length});
  }
  for(const p of sites)add(1n<<BigInt(ix.get(p+45)),1,p+45,1,1);
  for(let d=1;3*d<90;d++)for(let a=0;a<90;a++){
    let field=0n,lc=0,n=0;
    for(let k=0;k+1<caps.length&&a+k*d<90;k++) {
      const p=a+k*d;
      if(known>>BigInt(p)&1n)lc++;
      else if(ix.has(p)){field|=1n<<BigInt(ix.get(p));n++;}
      const b=caps[k+1]-lc;
      if(b<0)throw Error('invalid left capacity');
      if(b<n)add(field,b,a,d,k+1);
    }
  }
  const rows=[...choices.values()],n=sites.length,m=rows.length;
  const D=Array.from({length:m+1},()=>new Float64Array(n+1)),B=[],N=[];
  for(let i=0;i<m;i++){let r=rows[i];B[i]=n+i;for(let j=0;j<n;j++)D[i][j]=Number(r.support>>BigInt(j)&1n);D[i][n]=r.b;}
  for(let j=0;j<n;j++){N[j]=j;D[m][j]=-1;}
  const eps=1e-8;let pivots=0;
  while(true){
    let p=-1;for(let j=0;j<n;j++)if(D[m][j]<-eps&&(p===-1||D[m][j]<D[m][p]-eps||Math.abs(D[m][j]-D[m][p])<=eps&&N[j]<N[p]))p=j;
    if(p===-1)break;
    let r=-1;
    for(let i=0;i<m;i++)if(D[i][p]>eps && (r===-1||D[i][n]/D[i][p]<D[r][n]/D[r][p]-eps||
        Math.abs(D[i][n]/D[i][p]-D[r][n]/D[r][p])<=eps&&B[i]<B[r]))r=i;
    if(r===-1||++pivots>5000)throw Error('unbounded or cycling cover dual');
    const pivot=D[r][p];
    for(let j=0;j<=n;j++)if(j!==p)D[r][j]/=pivot;
    for(let i=0;i<=m;i++)if(i!==r&&Math.abs(D[i][p])>1e-14) {
      const a=D[i][p];for(let j=0;j<=n;j++)if(j!==p)D[i][j]-=a*D[r][j];D[i][p]=-a/pivot;
    }
    D[r][p]=1/pivot;[B[r],N[p]]=[N[p],B[r]];
  }
  let best;
  for(const den of [1,2,3,4,6,8,10,12,16,24,40,60,120,240,1000,10000]){
    const weights=new Map(),covered=Array(n).fill(0);
    function record(i,w){if(!w)return;weights.set(i,(weights.get(i)||0)+w);
      for(let j=0;j<n;j++)if(rows[i].support>>BigInt(j)&1n)covered[j]+=w;}
    for(let j=0;j<n;j++)if(N[j]>=n)record(N[j]-n,Math.max(0,Math.ceil(den*D[m][j]-1e-8)));
    for(let j=0;j<n;j++)if(covered[j]<den)record(j,den-covered[j]);
    if(covered.some(v=>v<den))throw Error('noncover');
    const terms=[...weights].map(([i,weight])=>({start:rows[i].start,step:rows[i].step,
      length:rows[i].length,b:rows[i].b,weight}));
    const cost=terms.reduce((a,r)=>a+r.weight*r.b,0);
    const cert={den,cost,bound:Math.floor(cost/den),terms};
    if(!best||cert.bound<best.bound||cert.bound===best.bound&&terms.length<best.terms.length)best=cert;
  }
  const values=Array(n).fill(0);
  for(let i=0;i<m;i++)if(B[i]<n)values[B[i]]=D[i][n];
  return {cert:best,pivots,rows:m,relaxed:D[m][n],values:sites.map((p,i)=>[p,values[i]])};
}

/** Split only the exceptions to a fractional progression cover. Every terminal uses integer weights. */
export function conditionalCover(seed, goal, caps, previously=null) {
  const full=(1n<<45n)-1n,left=BigInt(seed);
  const pop=w=>{let n=0;while(w){w&=w-1n;n++;}return n;};
  let nodes=0,splits=0,leaves=0,greatest=0,terms=0;
  function go(on,off,depth) {
    const known=left | on<<45n;
    const blocked=rightBlocked(known);
    if(on&blocked)throw Error('inconsistent positive branch');
    const available=full&~(on|off|blocked);
    let r=depth===0?previously:null;
    if(!r || r.cert.bound+pop(on)>goal)r=fractionalRight(seed,available,caps,on);
    nodes++;greatest=Math.max(greatest,depth);
    if(r.cert.bound+pop(on)<=goal){leaves++;terms+=r.cert.terms.length;return {dual:r.cert};}
    let best=-Infinity,site=-1;
    for(const [j,v] of r.values)if(v>1e-7 && v<1-1e-7){
      const newly=rightBlocked(known|(1n<<BigInt(j+45)))&available;
      const score=4*pop(newly)+Math.min(v,1-v)*8-j/80;
      if(score>best){best=score;site=j;}
    }
    if(site===-1){
      const live=Array.from({length:45},(_,i)=>i).filter(i=>available>>BigInt(i)&1n);
      if(!live.length)throw Error('actual obstruction to upper bound');
      site=live[0];
    }
    const bit=1n<<BigInt(site);
    splits++;
    return {site:site+45,absent:go(on,off|bit,depth+1),present:go(on|bit,off,depth+1)};
  }
  const tree=go(0n,0n,0);
  return {seed,goal,nodes,splits,leaves,greatest,terms,tree};
}

/** Translate right-side duals to the original full-board affine certificate format. */
export function toAffineCertificate(result,caps) {
  const seed=BigInt(result.seed),full=(1n<<45n)-1n;
  const flags=Array.from({length:90},(_,i)=>1n<<BigInt(i));
  const pop=w=>{let n=0;while(w){w&=w-1n;n++;}return n;};
  const all=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    const sites=[a,a+d,a+2*d,a+3*d];
    all.push({a,d,mask:sites.reduce((m,i)=>m|flags[i],0n)});
  }
  let minSlack=Infinity,totalWindows=0,added=0;
  function translate(t,on,off){
    if(t.site!==undefined)return ['s',t.site,translate(t.present,on|flags[t.site],off),
      translate(t.absent,on,off|flags[t.site])];
    const yes=seed|on,no=(full^seed)|off;
    const d=t.dual.den,coeff=Array(90).fill(0),rows=[];
    function window(a,g,k,w){
      if(!Number.isSafeInteger(w)||w<=0||a<0||g<=0||k<=0||a+(k-1)*g>=90||k>=caps.length)throw Error('bad window');
      rows.push([a,g,k,caps[k],w]);
      for(let j=0;j<k;j++)coeff[a+j*g]+=w;
    }
    let charged=0;
    for(const term of t.dual.terms){
      const {start:a,step:g,length:k,weight:w,b}=term;
      let fixed=0;for(let j=0;j<k;j++)if(yes&flags[a+j*g])fixed++;
      if(caps[k]-fixed!==b)throw Error('incorrect conditional right charge');
      charged+=w*b;window(a,g,k,w);
    }
    if(charged!==t.dual.cost||Math.floor(charged/d)+pop(on)>result.goal)throw Error('right bound differs');
    for(let i=45;i<90;i++){
      if((yes|no)&flags[i] || coeff[i]>=d)continue;
      const r=all.find(r=>(r.mask&~yes)===flags[i]);
      if(!r)throw Error('uncovered free physical site '+i);
      window(r.a,r.d,4,d-coeff[i]);added++;
    }
    const cost=rows.reduce((n,r)=>n+r[3]*r[4],0);
    let slack=0,bonus=0;
    for(let i=0;i<90;i++){
      if(!(no&flags[i]))slack+=Math.max(0,d-coeff[i]);
      if(yes&flags[i])bonus+=Math.max(0,coeff[i]-d);
    }
    const margin=d*(pop(seed)+result.goal+1)+bonus-cost-slack;
    if(margin<1)throw Error('original affine certificate does not imply the claimed integer bound');
    minSlack=Math.min(minSlack,margin);totalWindows+=rows.length;
    return ['l',d,rows];
  }
  const certificate=translate(result.tree,0n,0n);
  return {word:result.seed,goal:result.goal,certificate,minSlack,totalWindows,forcedWindows:added};
}

/** Shorten a verified integer inequality while rechecking the original 90 physical coordinates. */
export function compressAffine(record) {
  const board=Array.from({length:90},(_,i)=>1n<<BigInt(i)),half=(1n<<45n)-1n;
  const seed=BigInt(record.word);
  let before=0,after=0,oldWeights=0,newWeights=0;
  function visit(t,yes,no){
    if(t[0]==='s')return ['s',t[1],visit(t[2],yes|board[t[1]],no),visit(t[3],yes,no|board[t[1]])];
    const original=t[2],Q=t[1],known=yes.toString(2).replace(/0/g,'').length;
    const sites=board.map((b,i)=>!(b&(yes|no))?i:-1).filter(i=>i>=0);
    const index=new Map(sites.map((s,i)=>[s,i]));
    const rows=original.map(([a,g,k,cap,w])=>{
      let b=cap,support=[];
      for(let i=0;i<k;i++){const p=a+i*g;if(yes&board[p])b--;else if(index.has(p))support.push(index.get(p));}
      if(b<0)throw Error('invalid original floor');
      return {b,support,geometry:[a,g,k,cap],w};
    });
    const originalCost=(den,weights)=>{
      const cover=Array(sites.length).fill(0);let cost=0;
      for(let j=0;j<weights.length;j++){cost+=weights[j]*rows[j].b;for(const i of rows[j].support)cover[i]+=weights[j];}
      for(const c of cover)cost+=Math.max(0,den-c);
      return cost+den*known;
    };
    if(originalCost(Q,rows.map(r=>r.w))>=41*Q)throw Error('uncertified input leaf');
    let best={den:Q,weights:rows.map(r=>r.w)};
    function penalty(v){return v.weights.reduce((a,w)=>a+(!w?0:14+Math.ceil(Math.log2(w+1))/9),Math.log2(v.den+1)/12);}
    let score=penalty(best);
    for(const den of [...new Set([1,2,3,4,6,8,12,16,24,40,60,120,240,Q])]){
      let weights=rows.map(r=>Math.min(den,Math.round(r.w*den/Q)));
      const coverage=Array(sites.length).fill(0);
      for(let j=0;j<rows.length;j++)if(weights[j])for(const i of rows[j].support)coverage[i]+=weights[j];
      for(let pass=0;pass<4;pass++){
        let changed=false;
        for(let jj=0;jj<rows.length;jj++){
          const j=pass%2===0?jj:rows.length-1-jj,r=rows[j],old=weights[j];
          const deficits=r.support.map(i=>Math.max(0,den-coverage[i]+old)).sort((a,b)=>b-a);
          const next=deficits[r.b]??0;
          if(next===old)continue;
          for(const i of r.support)coverage[i]+=next-old;
          weights[j]=next;changed=true;
        }
        if(!changed)break;
      }
      let total=originalCost(den,weights);
      if(total>=41*den)continue;
      // Spend the strict slack on removing entire windows, favoring the smallest cost increase.
      while(true){
        let chosen=-1,inc=Infinity;
        for(let j=0;j<rows.length;j++){
          const w=weights[j];if(!w)continue;const r=rows[j];
          let delta=-r.b*w;
          for(const i of r.support)delta+=Math.max(0,den-coverage[i]+w)-Math.max(0,den-coverage[i]);
          if(delta<inc){inc=delta;chosen=j;}
        }
        if(chosen<0||total+inc>=41*den)break;
        const w=weights[chosen];for(const i of rows[chosen].support)coverage[i]-=w;
        weights[chosen]=0;total+=inc;
      }
      const candidate={den,weights},value=penalty(candidate);
      if(value<score){best=candidate;score=value;}
    }
    if(originalCost(best.den,best.weights)>=41*best.den)throw Error('compression invalidated the bound');
    const out=rows.flatMap((r,i)=>best.weights[i]?[[...r.geometry,best.weights[i]]]:[]);
    before+=rows.length;after+=out.length;
    oldWeights+=rows.reduce((a,r)=>a+r.w,0);newWeights+=out.reduce((a,w)=>a+w[4],0);
    return ['l',best.den,out];
  }
  const certificate=visit(record.certificate,seed,half^seed);
  return {word:record.word,certificate,before,after,oldWeights,newWeights};
}
