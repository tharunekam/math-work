const fs=require('node:fs');
const W=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const E=new Set(W.edges),[x,y]=W.pair,root=(1<<x)|(1<<y);
if(E.size!==W.edges.length||E.size!==W.size||x===y||Math.max(x,y)>=W.n)throw Error('invalid count or mark');
let codegree=0,quads=0;for(const t of E){if(!Number.isInteger(t)||t<=0||t>=2**W.n||t.toString(2).replace(/0/g,'').length!==3)throw Error('invalid triple');if((t&root)===root)codegree++;}
for(let a=0;a<W.n;a++)for(let b=a+1;b<W.n;b++)for(let c=b+1;c<W.n;c++)for(let d=c+1;d<W.n;d++){const m=1<<a|1<<b|1<<c|1<<d;quads++;if([a,b,c,d].every(v=>E.has(m^(1<<v))))throw Error('ordinary tetrahedron');}
if(codegree!==W.degree)throw Error('incorrect codegree');console.log(JSON.stringify({n:W.n,edges:E.size,codegree,quadruples:quads,tetrahedra:0}));
