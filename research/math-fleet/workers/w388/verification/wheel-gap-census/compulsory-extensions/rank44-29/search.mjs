// Finite rank-44 omitted-prime search. The first eight primes are forced by the
// threshold-616 theorem. The seventh odd row, 19, is assigned by CRT with the
// preceding odd primes. The compulsory eighth odd row, 23, branches explicitly.
const W = 307, omit = 29, slots = 36;
const forced = [3, 5, 7, 11, 13, 17, 19];
const period = forced.reduce((a,b)=>a*b,1);
function isPrime(n) {
  if (n<2) return false;
  for (let k=2;k*k<=n;k++) if(n%k===0) return false;
  return true;
}
const labels=[];
for (let p=3;p<W;p+=2) if(isPrime(p)&&p!==omit&&!forced.includes(p)) labels.push(p);
function mirror(a) { return (period-(a+W+1)%period)%period; }

function rootScreen(lo,hi) {
  if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<0||hi>period||lo>hi) throw Error('range');
  const units=new Uint8Array(hi-lo+W+1).fill(1);
  for(const p of forced) for(let j=(p-lo%p)%p;j<units.length;j+=p) units[j]=0;
  const cols=labels.map(p=>{const occ=new Uint8Array(p),freq=new Uint16Array(W+1);freq[0]=p;return {p,occ,freq,top:0};});
  const tops=new Uint16Array(W+1);tops[0]=labels.length;
  let stock=0;
  function update(n,delta) {
    if(!units[n-lo])return;
    stock+=delta;
    for(const c of cols){
      const i=n%c.p,old=c.occ[i],next=old+delta;
      c.occ[i]=next;--c.freq[old];++c.freq[next];
      const t=c.top;
      if(next>t){--tops[t];++tops[next];c.top=next;}
      else if(!c.freq[t]){--tops[t];++tops[t-1];c.top=t-1;}
    }
  }
  for(let x=lo+1;x<=lo+W;x++)update(x,1);
  const pending=[];let representatives=0;
  for(let a=lo;a<hi;a++){
    if(a<=mirror(a)){
      representatives++;let bound=slots,room=slots;
      for(let t=Math.ceil(W/labels[0]);t>=2&&room;t--){
        let count=Math.min(room,tops[t]);room-=count;bound+=count*(t-1);
      }
      if(bound>=stock)pending.push(a);
    }
    update(a+1,-1);update(a+W+1,1);
  }
  return {representatives,pending};
}

function searchPhase(a,budget) {
  const masks=labels.map(p=>Uint16Array.from({length:W+1},(_,x)=>x%p));
  const hist=labels.map(p=>new Uint16Array(p));
  let nodes=0,cutoff=false,witness=null;
  function branch(s,i,b,chosen,privacy) {
    if(++nodes>budget){cutoff=true;return false;}
    if(s.length<=b){witness={chosen:chosen.slice(),singleton:s.slice()};return true;}
    if(!b||i===labels.length)return false;
    const capacities=new Uint16Array(W+1);
    let first;
    for(let j=i;j<labels.length;j++){
      const row=hist[j];row.fill(0);let top=0;
      for(const x of s){let k=++row[masks[j][x]];if(k>top)top=k;}
      if(j===i)first=Uint16Array.from(row);else if(top>1)++capacities[top];
    }
    let room=b-1,cap=b-1,extra=1;
    for(let top=Math.ceil(W/labels[i]);top>=2;--top){
      let take=Math.min(room,capacities[top]);room-=take;cap+=take*(top-1);
      if(take<capacities[top]){extra=top;break;}
    }
    let best=Math.max(...first),p=labels[i];
    if(cap+Math.max(best,extra)<s.length)return false;
    if(p!==23&&cap+extra>=s.length){
      if(branch(s,i+1,b,chosen,privacy))return true;
      if(cutoff)return false;
    }
    for(let r=0;r<p;r++){
      if(first[r]<2||cap+first[r]<s.length)continue;
      const next=[];let feasible=true;
      for(const [required,possible] of privacy){
        let remain=possible.filter(x=>masks[i][x]!==r);
        if(remain.length<required){feasible=false;break;}
        next.push([required,remain]);
      }
      if(!feasible)continue;
      next.push([p===23?2:1,s.filter(x=>masks[i][x]===r)]);
      chosen.push([p,r]);
      if(branch(s.filter(x=>masks[i][x]!==r),i+1,b-1,chosen,next))return true;
      chosen.pop();if(cutoff)return false;
    }
    return false;
  }
  const all=Array.from({length:W},(_,i)=>i+1),stock=all.filter(x=>forced.every(p=>(a+x)%p));
  const privacy=forced.map(p=>[2,all.filter(x=>(a+x)%p===0&&forced.every(q=>q===p||(a+x)%q!==0))]);
  if(privacy.some(t=>t[1].length<2))nodes=1;
  else branch(stock,0,slots,[],privacy);
  return {nodes,cutoff,witness};
}

function auditRange(lo,hi,budget=1000){
  const {representatives,pending}=rootScreen(lo,hi);
  let direct=0,states=representatives-pending.length;
  const unresolved=[],nontrivial=[];
  for(const a of pending){
    const v=searchPhase(a,budget);
    if(v.witness)return {lo,hi,representatives,phase:a,witness:v.witness,nodes:v.nodes};
    if(v.cutoff){unresolved.push(a);continue;}
    ++direct;states+=v.nodes;
    if(v.nodes>1)nontrivial.push([a,v.nodes]);
  }
  return {lo,hi,budget,period,representatives,rootRejected:representatives-pending.length,
    completeDirectPhases:direct,certifiedRepresentativeStates:states,unresolved,nontrivial};
}
if (process.argv.length === 5) {
  const [lo,hi,budget]=process.argv.slice(2).map(Number);
  console.log(JSON.stringify(auditRange(lo,hi,budget)));
}
