#!/usr/bin/env node
// Read the exact flattened submission and report compiler-relevant named scopes.
// This lexical check complements an actual Lean build.
const fs=require('node:fs');
const crypto=require('node:crypto');
function audit(inline) {
let stripped='',depth=0;for(let i=0;i<inline.length;){let c=inline[i],p=inline.slice(i,i+2);if(depth>0){if(p==='/-'){depth++;stripped+='  ';i+=2;}else if(p==='-/'){depth--;stripped+='  ';i+=2;}else{stripped+=c==='\n'?'\n':' ';i++}continue}if(p==='--'){let j=inline.indexOf('\n',i);if(j<0)j=inline.length;stripped+=' '.repeat(j-i);i=j;continue}if(p==='/-'){depth=1;stripped+='  ';i+=2;continue}stripped+=c;i++;}if(depth)throw Error('unterminated comment');
const ls=stripped.split('\n'),raw=inline.split('\n');let scopes=[],boundaries=[],decls=[],cmds=[],issues=[],nsImports=[],cur='R1 excerpts';const body=n=>scopes.filter(v=>v.kind==='namespace').map(v=>v.name).join('.');
for(let i=0;i<ls.length;i++){let x=ls[i].trim(),r=raw[i].trim(),lin=i+1,m;if((m=/^-- (W863\w+)$/.exec(r))){boundaries.push({module:m[1],line:lin,scopes:scopes.map(x=>x.name)});cur=m[1];}
if(!x)continue;
if((m=/^namespace\s+([^\s]+)/.exec(x))){scopes.push({kind:'namespace',name:m[1],line:lin});continue}if((m=/^(?:noncomputable\s+)?section(?:\s+([^\s]+))?$/.exec(x))){scopes.push({kind:'section',name:m[1]||'',line:lin});continue}
if((m=/^end(?:\s+([^\s]+))?$/.exec(x))){const f=scopes.pop();if(!f||m[1]&&f.name!==m[1])issues.push([lin,x,f]);continue;}
if(/^open\s/.test(x)){nsImports.push([cur,lin,body(),x]);continue;}
let y=x.replace(/^(?:@\[[^\]]*\]\s*)+/,'');if((m=/^((?:(?:private|protected|noncomputable|unsafe|partial)\s+)*)(theorem|lemma|def|abbrev|inductive|structure|class|instance)\b\s+([^\s:({\[]+)/.exec(y))){let name=m[3].replace(/[,:]$/,'');let prefix=body();const full=name.startsWith('_root_.')?name.slice(7):prefix?prefix+'.'+name:name;decls.push({full,name,ns:prefix,kind:m[2],private:m[1].includes('private'),owner:cur,line:lin});continue}
if(/^(?:open|variable|universe|set_option|attribute|export|notation|scoped|local|noncomputable|include|omit|macro|syntax)\b/.test(x))cmds.push([cur,lin,body(),x.slice(0,130)]);
}let groups={};for(const t of decls)(groups[t.full]??=[]).push(t);return {scopeEnd:scopes,scopeIssues:issues,boundaries,decls,open:nsImports,commands:cmds,duplicates:Object.entries(groups).filter(([k,s])=>s.length>1)};}
const [candidate]=process.argv.slice(2);
if (!candidate) throw Error('usage: node audit_flat_lean_scope.cjs candidate.lean');
const source=fs.readFileSync(candidate,'utf8'), v=audit(source);
const dig=crypto.createHash('sha256').update(source).digest('hex');
const report={sha256:dig,modules:v.boundaries.length,openAtModuleBoundary:v.boundaries.filter(row=>row.scopes.length),scopeEnd:v.scopeEnd,mismatchedEnds:v.scopeIssues,explicitDeclarations:v.decls.length,private:v.decls.filter(row=>row.private).length,duplicateQualifiedNames:v.duplicates,globalOpen:v.open.filter(row=>!row[2]),globalScopeCommands:v.commands.filter(row=>!row[2]),globalInstanceDeclarations:v.decls.filter(row=>row.kind==='instance')};
console.log(JSON.stringify(report,null,2));
if (report.openAtModuleBoundary.length || report.scopeEnd.length || report.mismatchedEnds.length || report.duplicateQualifiedNames.length) process.exitCode=1;
