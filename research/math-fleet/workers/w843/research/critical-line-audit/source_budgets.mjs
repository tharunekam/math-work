import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
function measurePackages(files,manifest) {
 const octets = text => unescape(encodeURIComponent(text)).length;
 function strip(source) {
   let out='',depth=0;
   for(let i=0;i<source.length;i++){
     const pair=source.slice(i,i+2);
     if(pair==='/-'){depth++;out+='  ';i++;continue}
     if(depth&&pair==='-/'){depth--;out+='  ';i++;continue}
     if(!depth&&pair==='--'){while(i<source.length&&source[i]!=='\n'){out+=' ';i++}if(i<source.length)out+='\n';continue}
     out+=depth&&source[i]!=='\n'?' ':source[i];
   }
   if(depth)throw Error('unbalanced comment');
   return out;
 }
 const others=/^(?:(?:public|private|protected|noncomputable|nonrec|scoped|local)\s+)*(?:module|prelude|import|namespace|section|noncomputable section|end|open|variable|universe|include|omit|attribute|export|set_option|notation\w*|infix\w*)\b/;
 const decl=/^(?:@\[[^\]]+\]\s*)*(?:(?:public|private|protected|noncomputable|nonrec|scoped|local)\s+)*(def|abbrev|lemma|theorem|instance|class|structure|inductive|opaque)\b\s*([^\s({:[⦃]*)(.*)/;
 const entries=[],lookup=new Map(),mods=new Map(),overhead={},implicit=[];
 const rad=(name,key)=>{if(!name)return;const arr=lookup.get(name)??[];if(!arr.includes(key))arr.push(key);lookup.set(name,arr)};
 for(const header of manifest.order){
   const name=header.module,original=files[header.path],clean=strip(original),lines=clean.split('\n'),src=original.split('\n'),scope=[],available=new Set([name]),local=[];
   for(const imp of header.local_imports){for(const k of mods.get(imp)||[])available.add(k)}
   mods.set(name,available);
   let now=null,attrs='',total=0; const next=(end)=>{if(!now)return;now.end_line=end;now.clean=lines.slice(now.line-1,end).map(v=>v.trimEnd()).filter(Boolean).join('\n');now.bytes=octets(now.clean+'\n');total+=now.bytes;now=null;};
   for(let i=0;i<lines.length;i++){
     const l=lines[i];if(!l.trim()||/^\s/.test(l))continue;
     const mt=l.match(decl),ot=l.match(others);if(!mt&&!ot&&!l.startsWith('@['))continue;
     next(i);if(l.startsWith('@[')&&!mt){attrs+=l;continue}
     if(mt){const [,kind,stem]=mt,key=name+'@'+(i+1),id=stem||'__anonymous_'+(i+1),fullname=[...scope.filter(x=>x.kind==='namespace').map(x=>x.name),id].join('.');
       const rec={key,module:name,line:i+1,kind,short:id.split('.').at(-1),name:fullname,attributes:attrs+l.slice(0,l.indexOf(kind)),source_name:id};entries.push(rec);now=rec;rad(fullname,key);rad(id,key);rad(rec.short,key);local.push(key);if(kind==='instance'||/@\[[^\]]*(?:simp|norm_cast|fun_prop|ext|aesop|instance|gcongr|positivity|mono)/.test(rec.attributes))implicit.push(key)
     }else if(l.startsWith('namespace '))scope.push({kind:'namespace',name:l.slice(10).trim().split(/\s/)[0]});else if(/^(?:noncomputable\s+)?section\b/.test(l))scope.push({kind:'section',name:l.replace(/^(?:noncomputable\s+)?section\b/,'').trim()});else if(/^end\b/.test(l)&&scope.length)scope.pop();
     attrs='';
   }
   next(lines.length);overhead[name]=octets(clean.split('\n').map(v=>v.trimEnd()).filter(Boolean).join('\n')+'\n')-total;
 }
 const by=new Map(entries.map(e=>[e.key,e]));const ids=t=>t.match(/[\p{L}_][\p{L}\p{N}\p{M}_'.]*/gu)??[];
 function refs(t,src){const set=new Set();for(let id of ids(t)){id=id.replace(/\.+$/,'');const last=id.split('.').at(-1);for(const x of new Set([...(lookup.get(id)??[]),...(lookup.get(last)??[])])){const rec=by.get(x);if(!src||((mods.get(src.module).has(rec.module))&&(rec.module!==src.module||rec.line<=src.line)))set.add(x);}}return set}
 const cache=new Map();function graph(e){if(!cache.has(e.key))cache.set(e.key,[...refs(e.clean,e)]);return cache.get(e.key)}
 function close(seeds,implicitRules){let frontier=[...seeds],used=new Set(),modules=new Set();while(frontier.length){let key=frontier.pop();if(used.has(key))continue;used.add(key);const row=by.get(key);if(!modules.has(row.module)){modules.add(row.module);if(implicitRules)for(const k of implicit)if(by.get(k).module===row.module)frontier.push(k)}frontier.push(...graph(row));}
  const parts=manifest.order.filter(x=>modules.has(x.module)).map(x=>{let here=entries.filter(e=>e.module===x.module&&used.has(e.key));return{module:x.module,declarations:here.length,explicit_bytes:here.reduce((n,e)=>n+e.bytes,0),command_bytes:overhead[x.module]};});
  return {seeds:seeds.map(k=>by.get(k).name),declarations:used.size,modules:parts.length,bytes:parts.reduce((n,q)=>n+q.explicit_bytes+q.command_bytes,0),parts,keys:[...used].sort()};
 }
 const roots={both:['isExponentPair_zero_one','IsExponentPair.vanDerCorputA','IsExponentPair.vanDerCorputB','isExponentPairBound_iff_nonAsymptotic','iteratedDerivWithin_log_eq_rpow_neg_one','IsApproximateModelPhaseFunction','exponentialSumAt'],A:['IsExponentPair.vanDerCorputA'],B:['IsExponentPair.vanDerCorputB'],normalization:['isExponentPairBound_iff_nonAsymptotic','iteratedDerivWithin_log_eq_rpow_neg_one']};
 let report={provider:manifest.provider_sha,raw_bytes:manifest.closure_bytes,source_declarations:entries.length,commands_retained:'All non-declaration source in each reached module. Two counts use explicitly mentioned names and then additional export attributes and instances. Proof scripts and implicit elaboration can reach other declarations; this is a source estimate only.',estimates:{}};for(const [k,rr] of Object.entries(roots)){const seeds=rr.flatMap(a=>lookup.get(a)??[]);if(!seeds.length)throw Error('no root for '+k);report.estimates[k]={lexical:close(seeds,false),with_implicit_attributes:close(seeds,true)};}return report;
}
const [provider,manifestFile,output]=process.argv.slice(2);
const manifest=JSON.parse(readFileSync(manifestFile,'utf8'));
const files=Object.fromEntries(manifest.order.map(row=>[row.path,readFileSync(join(provider,row.path),'utf8')]));
writeFileSync(output,JSON.stringify(measurePackages(files,manifest),null,2)+'\n');
