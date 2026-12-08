const W = 307, omit = 29, slots = 35;
const forced = [3, 5, 7, 11, 13, 17, 19, 23];
const period = forced.reduce((a,b)=>a*b,1);
function isPrime(n) {
  if (n<2) return false;
  for (let k=2;k*k<=n;k++) if(n%k===0) return false;
  return true;
}
const labels=[];
for (let p=3;p<W;p+=2) if(isPrime(p)&&p!==omit&&!forced.includes(p)) labels.push(p);
function mirror(a) { return (period-(a+W+1)%period)%period; }

const masks=labels.map(p=>Uint16Array.from({length:W+1},(_,x)=>x%p));
  const hist=labels.map(p=>new Uint16Array(p));
function searchPhase(a,budget,choice31) {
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
    if(p!==23 && (p!==31 || choice31<0) && cap+extra>=s.length){
      if(branch(s,i+1,b,chosen,privacy))return true;
      if(cutoff)return false;
    }
    for(let r=0;r<p;r++){
      if((p===31 && choice31!==r)||first[r]<2||cap+first[r]<s.length)continue;
      const next=[];let feasible=true;
      for(const [required,possible] of privacy){
        let remain=possible.filter(x=>masks[i][x]!==r);
        if(remain.length<required){feasible=false;break;}
        next.push([required,remain]);
      }
      if(!feasible)continue;
      next.push([2,s.filter(x=>masks[i][x]===r)]);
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

function resolve23(phase,budget=4800) { const oldPeriod=4849845, branches=[],unfinished=[]; for(let t=0;t<23;t++){const lift=phase+t*oldPeriod,v=searchPhase(lift,budget);if(v.witness)return {phase,lift,budget,witness:v.witness};if(v.cutoff)unfinished.push(lift);else branches.push([lift,v.nodes]);} return {phase,budget,branches,unfinished};}
if(process.argv.length===5)console.log(JSON.stringify(searchPhase(Number(process.argv[2]),Number(process.argv[4]),Number(process.argv[3]))));
