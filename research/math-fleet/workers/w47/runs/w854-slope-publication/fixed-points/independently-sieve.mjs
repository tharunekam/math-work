import { readFileSync } from 'node:fs';
const verify = (sources)=>{
  const rows = sources.map(({slope,source}) => {
    const ranks = [...source.matchAll(/^theorem rank(\d+) : Nat\.primeCounting' (\d+) = (\d+) :=/gm)].map(m=>({index:Number(m[1]),argument:Number(m[2]),count:Number(m[3])}));
    const values = JSON.parse(source.match(new RegExp('^def values'+slope+' : List ℕ := (\\[[^\\n]+\\])$','m'))[1]);
    if(ranks.length!==values.length)throw Error('rank/trajectory mismatch');
    return {slope,ranks,values};
  });
  const queries = new Map();
  for(const {ranks} of rows)for(const {argument} of ranks)queries.set(argument,0);
  const largest = Math.max(...queries.keys())+200000;
  const root = Math.floor(Math.sqrt(largest)), primes = [], crossed = new Uint8Array(root+1);
  for(let n=3;n<=root;n+=2)if(!crossed[n]){
    primes.push(n);
    for(let a=n*n;a<=root;a+=2*n) crossed[a]=1;
  }
  const positions=[...queries.keys()].sort((x,y)=>x-y);
  const terminal = new Map();
  for(const {slope,values} of rows) {
    const argument=slope*(values.at(-1)+1322164)-20868473;
    for(let delta=0;delta<=3200;delta+=1)terminal.set(argument+delta*slope,0);
  }
  const points=[...new Set([...positions,...terminal.keys()])].sort((x,y)=>x-y);
  let next=0, count=1;
  const width=1<<17, block=new Uint8Array(width);
  for(let start=3;start<=largest;start+=2*width){
    const end=Math.min(start+2*width,largest+1);
    block.fill(0);
    for(const p of primes) {
      if(p*p>=end)break;
      let first=Math.max(p*p,Math.ceil(start/p)*p);
      if(!(first%2)) first+=p;
      for(let j=(first-start)/2;j<Math.ceil((end-start)/2);j+=p)block[j]=1;
    }
    let scan=0;
    while(next<points.length && points[next]<=end){
      const argument=points[next++];
      const stop=Math.ceil((argument-start)/2);
      for(;scan<stop;scan++)count+=1-block[scan];
      if(queries.has(argument))queries.set(argument,count);
      if(terminal.has(argument))terminal.set(argument,count);
    }
    for(;scan<Math.ceil((end-start)/2);scan++) count+=1-block[scan];
  }
  if(next!==points.length)throw Error('sieve coverage');
  return rows.map(({slope,ranks,values})=>{
    const cap=1748116320732; let a=1;
    for(let j=0;j<ranks.length;j++){
      const r=ranks[j];
      if(r.index!==j+1||r.count!==queries.get(r.argument)||r.argument!==slope*(a+1322164)-20868473)throw Error('unexpected rank '+r.index);
      const u=Math.max(a,Math.min(cap,r.count+1));
      if(u!==values[j]||u<=a)throw Error('unexpected link '+r.index);
      a=u;
    }
    const terminalProof=[];
    for(let n=ranks.length+1;n<=850;n++){
      const argument=slope*(a+1322164)-20868473, pi=terminal.get(argument);
      if(pi===undefined)throw Error('extend final rank coverage');
      const u=Math.max(a,Math.min(cap,pi+1));
      terminalProof.push({iteration:n,input:a,argument,primes_strictly_below:pi,output:u});
      if(u===a)break;
      a=u;
    }
    if(terminalProof.at(-1).input!==terminalProof.at(-1).output)throw Error('no stabilized value');
    return {slope, registered_lower_bound:values.at(-1), verified_rank_count:ranks.length, first_threshold_iteration:ranks.length, first_stationary_iteration:terminalProof.at(-1).iteration, result_at_850:a, final_transitions:terminalProof};
  });
};
if (process.argv.length !== 4) throw Error('Usage: node independently-sieve.mjs PATH_TO_SLOPE18.lean PATH_TO_SLOPE19.lean');
const result = verify([18, 19].map((slope, i) => ({slope, source: readFileSync(process.argv[2+i], 'utf8')})));
process.stdout.write(JSON.stringify(result, null, 2) + '\n');
