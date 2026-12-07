function auditLargestExponent() {
  const place=n=>10n**BigInt(String(n).length), primes=[];
  for(let p=2;p<=150;p++){let yes=true;for(let t=2;t*t<=p;t++)if(p%t===0){yes=false;break;}if(yes)primes.push(p);}
  const all=[],matches=[];
  const exponentData=new Map();
  for(const p of primes){
    let value=1n;const list=[];
    for(let a=1;a<100;a++){list.push({a,n:value,d:place(a)/10n,full:value*BigInt(p)});value*=BigInt(p);}
    exponentData.set(p,list);
  }
  for(let k=1;k<=26;k++){
    const counts={k,possible_terminal:[],supports:0,supports_with_budget:0,vectors:0,largest_value:"0"};
    for(let qi=k-1;qi<primes.length;qi++){
      const q=primes[qi], qb=BigInt(q);
      const coarse={n:15n*10n**BigInt(2*k-2),d:1n};
      let bound={n:3n*10n**BigInt(k)*place(q),d:2n*qb};
      if(k===1) bound={n:10n*(qb+1n),d:qb};
      else for(const p of primes.slice(0,qi).sort((a,b)=>Number(place(b)*BigInt(a)-place(a)*BigInt(b))).slice(0,k-2)){
        bound.n*=place(p);bound.d*=BigInt(p);
      }
      let hasTerminal=false;
      if(q>=11){
        const e=k+1, mn=qb**BigInt(k),md=place(e)/10n;
        hasTerminal=mn*coarse.d<coarse.n*md&&mn*bound.d<bound.n*md;
      } else for(const x of exponentData.get(q).slice(k))if(x.n*coarse.d<coarse.n*x.d&&x.n*bound.d<bound.n*x.d)hasTerminal=true;
      if(!hasTerminal)continue;
      if(k>=15)throw Error("unexpected high arity survives terminal scan");
      counts.possible_terminal.push(q);
      function support(inds,start,remain){
        if(remain){
          for(let i=start;i<=qi-remain;i++){inds.push(primes[i]);support(inds,i+1,remain-1);inds.pop();}
          return;
        }
        const ps=[...inds,q],rad=ps.reduce((p,n)=>p*BigInt(n),1n);
        let budget=BigInt(ps[0]+1)*10n**BigInt(k);
        for(const p of ps.slice(1))budget*=place(p);
        counts.supports++;
        let surviving=false;
        const ass=new Array(k).fill(1);
        function exponents(i,num,den,N){
          if(i<0){
            counts.vectors++;
            let digits="";for(let j=0;j<k;j++)digits+=String(ps[j])+ass[j];
            if(BigInt(digits)===N)matches.push({ps:[...ps],exponents:[...ass],N:String(N)});
            if(N>BigInt(counts.largest_value))counts.largest_value=String(N);
            return;
          }
          const p=ps[i],start=i===k-1?k:0;
          for(const x of exponentData.get(p).slice(start)){
            const nn=num*x.n,dd=den*x.d;
            if(nn*rad>=budget*dd){if(p>=11||x.a>=10)break;continue;}
            if(i===k-1)surviving=true;
            ass[i]=x.a;exponents(i-1,nn,dd,N*x.full);
          }
        }
        exponents(k-1,1n,1n,1n);
        if(surviving)counts.supports_with_budget++;
      }
      support([],0,k-1);
    }
    all.push(counts);
  }
  return {rows:all, matches,total_vectors:all.reduce((n,x)=>n+x.vectors,0),total_supports:all.reduce((n,x)=>n+x.supports,0)};
}
function replayExponentDominance() {
  const primeList=[];
  for(let n=2;n<151;n++)if(primeList.every(p=>n%p!==0))primeList.push(n);
  const width=n=>10n**BigInt(n.toString().length);
  const report=[],solutions=[];
  for(let k=1;k<=26;k++){
    let checked=0,maxN=0n,viableSupports=0;const tenth=10n**BigInt(k);
    for(let iq=k-1;iq<primeList.length;iq++){
      const q=primeList[iq],qb=BigInt(q);
      let qMinimum=null;
      if(q>=11)qMinimum=[qb**BigInt(k),width(k+1)/10n];
      else{
        for(let e=k+1;e<100;e++){const a=qb**BigInt(e-1),b=width(e)/10n;
          if(qMinimum===null||a*qMinimum[1]<b*qMinimum[0])qMinimum=[a,b];}
      }
      function check(support){
        const rad=support.reduce((v,p)=>v*BigInt(p),1n);
        let numerator=BigInt(support[0]+1)*tenth,denominator=rad;
        for(let i=1;i<support.length;i++)numerator*=width(support[i]);
        if(qMinimum[0]*denominator>=numerator*qMinimum[1])return;
        if(k>=15)throw Error("independent high-arity exclusion failed");
        viableSupports++;
        const ceiling=numerator*tenth,weights=support.map(p=>{
          let z=1n;const vals=[];
          for(let a=1;a<=99;a++){
            const ab=BigInt(a),digits=width(a),weight=100n*z/digits;
            if(100n*z%digits)throw Error("nonintegral weight");
            vals.push({a,weight,power:z*BigInt(p),block:BigInt(p)*digits+ab,width:width(p)*digits});z*=BigInt(p);
          }return vals;
        });
        const floor=[1n];for(let i=k-1;i>=0;i--){let v=weights[i];
          if(i===k-1)v=v.slice(k);floor.unshift(floor[0]*v.reduce((x,y)=>x<y.weight?x:y.weight,v[0].weight));}
        function walk(i,weight,N,C) {
          if(i===k){checked++;if(N>maxN)maxN=N;if(N===C)solutions.push(String(N));return;}
          for(const item of weights[i].slice(i===k-1?k:0)){
            const newWeight=weight*item.weight;
            if(newWeight*floor[i+1]*denominator>=ceiling){
              if(support[i]>=11||item.a>=10)break;continue;
            }
            walk(i+1,newWeight,N*item.power,C*item.width+item.block);
          }
        }
        walk(0,1n,1n,0n);
      }
      if(k===1){check([q]);continue;}
      for(let first=0;first+k-1<=iq;first++){
        const ps=primeList.slice(first+1,iq);
        ps.sort((x,y)=>Number(width(y)*BigInt(x)-width(x)*BigInt(y)));
        const head=primeList[first],best=[head,...ps.slice(0,k-2),q];
        let bn=BigInt(head+1)*tenth,bd=BigInt(head);
        for(const v of best.slice(1)){bn*=width(v);bd*=BigInt(v);}
        if(qMinimum[0]*bd>=qMinimum[1]*bn)continue;
        function sets(s,needed,start){
          if(!needed){check([...s,q]);return;}
          for(let j=start;j<=iq-needed;j++)sets([...s,primeList[j]],needed-1,j+1);
        }
        sets([head],k-2,first+1);
      }
    }
    report.push({k,checked,largest_value:String(maxN),viable_supports:viableSupports});
  }
  return {report,solutions};
}
import {readFileSync} from "node:fs";
const original=auditLargestExponent(),replay=replayExponentDominance();
const expected=JSON.parse(readFileSync(new URL("./largest-exponent-receipt.json",import.meta.url),"utf8"));
if(JSON.stringify(original)!==JSON.stringify(expected.reverse)||JSON.stringify(replay)!==JSON.stringify(expected.forward))throw Error("receipt mismatch");
for(const row of original.rows){
  const other=replay.report[row.k-1];
  if(row.vectors!==other.checked||row.largest_value!==other.largest_value||row.supports_with_budget!==other.viable_supports)throw Error("independent recursion mismatch");
}
if(original.matches.length||replay.solutions.length)throw Error("fixed point found");
if(103n**27n<=15n*100n**27n/10n||103n**99n<=15n*100n**99n||2n**99n<=100n*15n*10n**26n)throw Error("global anchor bound failed");
console.log(JSON.stringify({supports:original.total_supports,feasible:replay.report.reduce((s,r)=>s+r.viable_supports,0),complete_vectors:original.total_vectors,fixed_points:original.matches.length}));
