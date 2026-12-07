// Classify every prefix that could be covered by any number of integral
// dilates of the supplied finite sets of domino sizes. A prime in (m/2,m]
// excludes every m >= 2B for B the largest primitive size, since covering
// such a prime forces multiplier p and the scaled maximum is at least 2p.
export function classifyHomotheticPrefixes(families) {
 const distinct=new Map();
 for(const row of families){
   const labels=[...row.ks].sort((a,b)=>a-b);
   if(!labels.length||labels.some(k=>!Number.isSafeInteger(k)||k<1)||new Set(labels).size!==labels.length)throw Error("Invalid primitive template");
   const largest=labels.at(-1);
   if(largest<2)throw Error("Bertrand cutoff requires maximum at least two");
   distinct.set(labels.join(","),{labels,largest});
 }
 const patterns=[...distinct.values()],B=Math.max(...patterns.map(a=>a.largest)),limit=2*B;
 const earliest=Array(limit+1).fill(Infinity);
 let images=0,incidences=0;
 for(const {labels,largest} of patterns)
   for(let t=1;t*largest<=limit;t++){
     images++;for(const k of labels){incidences++;const q=t*k;earliest[q]=Math.min(earliest[q],t*largest);}
   }
 let obstruction=0,level=0;
 const admitted=[],excludedIntervals=[];
 for(let m=1;m<=limit;m++){
   if(earliest[m]>level){level=earliest[m];obstruction=m;}
   if(level<=m){admitted.push(m);continue;}
   const last=excludedIntervals.at(-1);
   if(last&&last[1]===m-1&&last[2]===obstruction)last[1]=m;
   else excludedIntervals.push([m,m,obstruction,Number.isFinite(level)?level:null]);
 }
 const final=[];
 for(const m of admitted){
   const full=(1n<<BigInt(m))-1n,rows=new Set(),columns=Array.from({length:m},()=>[]);
   for(const {labels,largest} of patterns)
     for(let t=1;t*largest<=m;t++)rows.add(labels.reduce((z,k)=>z|(1n<<BigInt(t*k-1)),0n));
   for(const row of rows)for(let z=row,k=0;z;z>>=1n,k++)if(z&1n)columns[k].push(row);
   const trail=[],memo=new Set();let nodes=0;
   function visit(rem){
     if(!rem)return true;if(memo.has(rem))return false;nodes++;
     let options=null;
     for(let z=rem,k=0;z;z>>=1n,k++)if(z&1n){
       const a=columns[k].filter(s=>!(s&~rem));if(!a.length){memo.add(rem);return false;}
       if(!options||a.length<options.length)options=a;
     }
     for(const s of options){trail.push(s);if(visit(rem^s))return true;trail.pop();}
     memo.add(rem);return false;
   }
   const solved=visit(full);
   final.push({m,available:rows.size,nodes,partitionsExist:solved,witness:solved?trail.map(x=>x.toString(16)):[]});
 }
 return {templates:patterns.length,maximumPrimitive:B,finiteCutoff:limit,dilationsChecked:images,
   labelOccurrences:incidences,allIncidenceCovered:admitted,excludedIntervals,exact:final};
}