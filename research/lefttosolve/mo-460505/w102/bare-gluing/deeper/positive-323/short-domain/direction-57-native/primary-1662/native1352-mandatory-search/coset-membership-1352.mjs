import {readFileSync,writeFileSync,existsSync,mkdirSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {loadEnvironment} from './screen-required-1352.mjs';
import {getTranslatedRunner} from './check-translated-1352.mjs';

export function projectCosetFlags(G,table) {
  const H=Array.from(new Set([0,...table.flatMap(([d])=>[d,G.opp[d]])]));
  if(H.length!==27||H.some(x=>H.some(y=>!H.includes(G.add(x,y)))))throw Error('not a 27-point vector subspace');
  const tag=new Int16Array(G.N).fill(-1),cells=[];
  for(let x=0;x<G.N;x++)if(tag[x]===-1){const c=H.map(h=>G.add(x,h)),idx=cells.length;for(const a of c){if(tag[a]!==-1)throw Error('bad coset partition');tag[a]=idx;}cells.push(c);}
  const defects=new Map(table),flags=G.flags.slice(),proof=new Map();
  for(let f=0;f<G.F;f++){
    const inside=G.positives[f],groups=new Map();
    for(const x of inside){const s=tag[x];if(!groups.has(s))groups.set(s,[]);groups.get(s).push(x);}
    for(const [c,group]of groups){
      if(group.length<2)continue;
      const other=inside.find(p=>tag[p]!==c);if(other===undefined)continue;
      const [x,y]=group,d=G.rep[G.sub(x,y)],t=defects.get(d);if(t===undefined)throw Error('missing host sign');
      const z=G.sub(t,G.add(x,y));if(tag[z]!==c||z===x||z===y)throw Error('wrong line in vector host');
      for(const p of cells[c])if(p!==x&&p!==y&&p!==z){
        const index=f*G.N+p,record=[f,x,y,other,p];if(flags[index]===1)return {impossible:record};
        if(!flags[index]){flags[index]=2;proof.set(index,record);}
      }
    }
  }
  return {flags,proof};
}

export function verifyCosetFlag(G,host,entry) {
  const [f,x,y,w,p]=entry,H=new Set([0,...host.flatMap(([d])=>[d,G.opp[d]])]),d=G.rep[G.sub(x,y)],t=new Map(host).get(d);
  if(G.flags[f*G.N+x]!==1||G.flags[f*G.N+y]!==1||G.flags[f*G.N+w]!==1||x===y||!H.has(G.sub(x,y))||H.has(G.sub(x,w))||!H.has(G.sub(x,p))||t===undefined)throw Error('invalid distinctness or incidence');
  const z=G.sub(t,G.add(x,y));if([x,y,z].includes(p))throw Error('point lies on common signed line');
}
function needed(G,projection,trace){
 const uses=[];
 const get=(f,p)=>{const e=projection.proof.get(f*G.N+p);if(e)uses.push(e);};
 for(const [kind,...q] of trace){
   if(kind==='join'||kind==='capacity')continue;
   if(kind==='outside'){get(q[0],q[1]);continue;}
   const [a,b,w,side,other]=q;
   if(side===0)get(b,G.add(other,w));else get(a,G.sub(other,w));
   if(kind==='cross_physical')get(q[8],q[11]);
 }
 return [...new Map(uses.map(r=>[r.toString(),r])).values()];
}
if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
const G=loadEnvironment(),[original,outdir]=process.argv.slice(2);
const rows=JSON.parse(readFileSync(original,'utf8')).first_possible_rows;mkdirSync(outdir,{recursive:true});
for(let i=0;i<rows.length;i++){
 const id=rows[i],file=join(outdir,'native19-'+id+'.json');if(existsSync(file))continue;
 const prefix=['7:1352','19:'+id],host=G.bank.get(prefix[1]),expansion=projectCosetFlags(G,host);
 let proof;
 if(expansion.impossible){verifyCosetFlag(G,host,expansion.impossible);proof={positive_contradiction:expansion.impossible};}
 else{
   const strengthened={...G,flags:expansion.flags},result=getTranslatedRunner(strengthened)(prefix);
   if(result.proof){
     const extra=needed(G,expansion,result.proof.trace);for(const e of extra)verifyCosetFlag(G,host,e);
     proof={translated:result,extra};
   }else proof={bounded:result,new_exteriors:expansion.proof.size};
 }
 writeFileSync(file,JSON.stringify({id,proof})+'\n');
 if(!proof.bounded)console.log(JSON.stringify({id,coset_exterior:proof.positive_contradiction||proof.extra.length,terminal:proof.translated?.checked.terminal}));
}
}

