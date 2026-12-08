const fs=require('node:fs'),path=require('node:path'),{encode,inspect}=require('./inputs/encode.cjs'),check=require('./check.cjs'),base=__dirname;
const regression=require('./regression.cjs')(check);
const solved=[];
for(let i=0;i<4;i++){
  const model=JSON.parse(fs.readFileSync(path.join(base,'inputs','candidate-'+i+'.json'),'utf8'));
  const cnf=encode(model),dir=path.join(base,'traces','case-'+i),r=JSON.parse(fs.readFileSync(path.join(dir,'receipt.json'),'utf8'));
  const proof=fs.readdirSync(dir).filter(x=>/^proof-\d+\.drup$/.test(x)).sort((a,b)=>parseInt(a.slice(6))-parseInt(b.slice(6))).flatMap(file=>fs.readFileSync(path.join(dir,file),'utf8').trimEnd().split('\n').map(l=>{
    const v=l.split(' ').map(Number);if(v.pop()!==0)throw Error('unterminated proof line');return v;
  }));
  if(proof.length!==r.lines)throw Error('truncated proof');
  const out=check(cnf,proof);solved.push({case:i,variables:cnf.variables,clauses:cnf.clauses.length,lines:proof.length,...out});
}
console.log(JSON.stringify({regression,solved},null,2));
