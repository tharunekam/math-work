
function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function sizes(n){const count=new Uint8Array(1<<n);for(let mask=1;mask<count.length;mask++)count[mask]=1+count[mask&(mask-1)];return count;}
function boundedRows(n,ordinary,holeCount,record){
  const full=(1<<n)-1,count=sizes(n),missing=n*(n-1)*(n-2)/6-ordinary.length-holeCount;
  const domains=[],maxima=[];
  for(let vertex=0;vertex<n;vertex++){
    const conflicts=ordinary.filter(t=>t&(1<<vertex)).map(t=>t^(1<<vertex));
    const options=[],maximum=new Uint8Array(1<<n);
    for(let mask=0;mask<=full;mask++){
      if(!(mask&(1<<vertex))&&conflicts.every(pair=>(mask&pair)!==pair)){
        const forks=count[mask]*(count[mask]-1)/2;
        options.push({mask,forks});maximum[mask]=forks;
      }else{
        for(let bits=mask;bits;bits&=bits-1)maximum[mask]=Math.max(maximum[mask],maximum[mask^(bits&-bits)]);
      }
    }
    options.sort((a,b)=>b.forks-a.forks);
    domains.push(options);maxima.push(maximum);
  }
  const row=Array(n).fill(0),allowed=Array.from({length:n},(_,i)=>full^(1<<i));
  let nodes=0,assignments=0;
  function visit(undecided,forks){
    nodes++;
    if(!undecided){if(forks===missing){assignments++;record(row.slice());}return;}
    let cap=forks;
    for(let bits=undecided;bits;bits&=bits-1){const i=31-Math.clz32(bits&-bits);cap+=maxima[i][allowed[i]];}
    if(cap<missing)return;
    let vertex=-1,best=10000,ownFloor=0;
    for(let bits=undecided;bits;bits&=bits-1){
      const i=31-Math.clz32(bits&-bits),floor=missing-cap+maxima[i][allowed[i]];
      let compatible=0;
      for(const option of domains[i]){
        if(option.forks<floor)break;
        if(!(option.mask&~allowed[i])&&++compatible>=best)break;
      }
      if(compatible<best){vertex=i;best=compatible;ownFloor=floor;}
    }
    const rest=undecided^(1<<vertex);
    for(const option of domains[vertex]){
      if(option.forks<ownFloor)break;
      if(option.mask&~allowed[vertex])continue;
      row[vertex]=option.mask;const changed=[];
      for(let bits=option.mask&rest;bits;bits&=bits-1){
        const i=31-Math.clz32(bits&-bits);
        if(allowed[i]&(1<<vertex)){allowed[i]^=1<<vertex;changed.push(i);}
      }
      visit(rest,forks+option.forks);
      for(const i of changed)allowed[i]|=1<<vertex;
    }
  }
  visit(full,0);return {nodes,assignments};
}


function triples(n){const out=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)out.push((1<<i)|(1<<j)|(1<<k));return out;}

const fs=require('node:fs'),assert=require('node:assert/strict');
const words=fs.readFileSync(__dirname+'/ordinary174.txt','utf8').trim().split(/\s+/),tr=triples(13);
const receipt=JSON.parse(fs.readFileSync(__dirname+'/receipt.json','utf8'));
assert.equal(words.length,138);
let nodes=0,assignments=0;
words.forEach((word,i)=>{
  assert.match(word,/^[01]{286}$/); const ordinary=tr.filter((_,j)=>word[j]==='1');
  assert.equal(ordinary.length,174);
  const result=boundedRows(13,ordinary,13,()=>{});
  assert.equal(result.nodes,receipt.perParent[i]);nodes+=result.nodes;assignments+=result.assignments;
});
assert.equal(nodes,receipt.nodes);assert.equal(assignments,0);
const row=receipt.H18Control,ordinary=new Set(tr.filter((_,j)=>words[0][j]==='1'));
let forks=0,holes=0;
for(let i=0;i<13;++i)for(let j=0;j<13;++j)if(row[i]>>j&1)assert.ok(!(row[j]>>i&1));
for(const t of tr){const f=row.reduce((k,r,i)=>k+Number(!!(t>>i&1)&&(r&(t^(1<<i)))===(t^(1<<i))),0);
assert.ok(f<=1 && (!f || !ordinary.has(t)));forks+=f;holes+=Number(!f&&!ordinary.has(t));}
assert.equal(holes,18);assert.equal(forks,94);
console.log(JSON.stringify({parents:words.length,nodes,assignments,H18Control:holes}));
