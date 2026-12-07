const fs=require('node:fs'),p=require('node:path'),{encode}=require('./models/encode.cjs'),check=require('./basis/check.cjs'),read=f=>JSON.parse(fs.readFileSync(f,'utf8')),base=__dirname,result=[];
for(const name of fs.readdirSync(p.join(base,'proofs')).sort((a,b)=>a-b)){const dir=p.join(base,'proofs',name),input=read(p.join(base,'models','p'+name+'.json')),cnf=encode(input),receipt=read(p.join(dir,'receipt.json')),proof=[];
for(const f of fs.readdirSync(dir).filter(x=>/^proof-\d+\.drup$/.test(x)).sort((a,b)=>parseInt(a.slice(6))-parseInt(b.slice(6)))){for(const line of fs.readFileSync(p.join(dir,f),'utf8').trimEnd().split('\n')){const c=line.split(' ').map(Number);if(c.pop()!==0)throw Error('unterminated clause');proof.push(c);}}
if(proof.length!==receipt.learned)throw Error('truncated proof');
result.push({profile:Number(name),canonicalHighInputs:input.shell.length,proofLines:proof.length,...check(cnf,proof)});
}console.log(JSON.stringify(result,null,2));
