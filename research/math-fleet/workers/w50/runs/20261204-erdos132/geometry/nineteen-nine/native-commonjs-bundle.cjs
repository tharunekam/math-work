'use strict';
const loader="\nconst modules=new Map();\nfunction normalize(path){const parts=[];for(const part of path.split('/')){if(part==='..')parts.pop();else if(part&&part!=='.')parts.push(part);}return parts.join('/');}\nfunction loadModule(path){\n if(modules.has(path))return modules.get(path).exports;\n const source=BUNDLE.sources[path];if(source===undefined)throw Error('Missing bundled module '+path);\n const holder={exports:{}};modules.set(path,holder);\n if(path.endsWith('.json')){holder.exports=JSON.parse(source);return holder.exports;}\n const directory=path.slice(0,path.lastIndexOf('/'));\n function scoped(request){return request.startsWith('.')?loadModule(normalize(directory+'/'+request)):require(request);}\n scoped.main=require.main;\n Function('module','exports','require','__filename','__dirname',source)(holder,holder.exports,scoped,path,directory);\n return holder.exports;\n}";
function createBundle(specification,trailer='module.exports=entry;'){
 if(!specification||typeof specification.entry!=='string'||!specification.sources||typeof specification.sources[specification.entry]!=='string')throw Error('Bundle entry source required');
 for(const [path,source]of Object.entries(specification.sources))if(typeof source!=='string')throw Error('Source text required for '+path);
 return "'use strict';\nconst BUNDLE="+JSON.stringify(specification)+';'+loader+'\nconst entry=loadModule(BUNDLE.entry);\n'+trailer+'\n';
}
module.exports={createBundle};
