'use strict';
const {radial,ordinal,perimeter,testPrincipal,mixed,gram,branch,congruentFrames,circlePtolemyCheck}=require('./verify_twelve_strong.js');
const {absoluteQuartets,diameterOrbits}=require('./verify_lower_endpoints.js');
function endpointSlicer(m,C,g,bits,cap=7){
 if(![6,7].includes(cap))throw Error("supported circle caps are six and seven");
 const base=congruentFrames(ordinal(bits,96,radial),cap),pc=new Map(),cache=new Map(),predicate=testPrincipal(perimeter(C));
 function prop(arg){const a=base(arg);if(!a.ok)return a;const why=circlePtolemyCheck(m,a.domains,a.circles,pc);return why?{ok:false,rule:why}:a;}
 const test=(m,d,c,f)=>mixed(m,d,c,predicate,f);
 function propagate(arg){const a=prop(arg);if(!a.ok)return {closed:true,terminal:a.rule};const why=test(m,a.domains,cache,gram);return why?{closed:true,terminal:why}:{g,domains:a.domains};}
 function children(root){const items=[];const r=branch(m,root,2,arg=>{items.push(arg);return {ok:false,rule:'partition'}},test,gram,cache);
 if(r.front||r.nodes!==1)throw Error('nonexhaustive split');
 if(!items.length)return {closed:r.closed,terminal:Object.keys(r.terms).join(',')};return items;}
 function scope(path){let v=propagate({m,w:g.w});for(const i of path){if(!v.domains)throw Error('path continues below terminal');const ch=children(v);if(!Array.isArray(ch)||!Number.isInteger(i)||i<0||i>=ch.length)throw Error('invalid path');v=propagate(ch[i]);}return v;}
 function split(path){const v=scope(path);if(!v.domains)return v;const ch=children(v);return Array.isArray(ch)?{branches:ch.length}:ch;}
 function grade(path,limit){const v=scope(path);if(!v.domains)return v;return branch(m,v,limit,prop,test,gram,cache);}
 return {split,grade};
}

if(require.main===module){const args=process.argv.slice(2),orbit=Number(args[0]),path=JSON.parse(args[1]||'[]'),action=args[2]||'split',limit=Number(action);if(action!=='split'&&!(Number.isSafeInteger(limit)&&limit>0))throw Error('invalid node limit');const order=args.find(a=>a.startsWith('--order='));const m=order?Number(order.slice(8)):11;const constants={7:3,8:5,9:7,10:9,11:11},C=constants[m];if(!C)throw Error('supported endpoint orders are 7 through 11');const g=diameterOrbits(m).records[orbit];if(!g)throw Error('unknown endpoint orbit');const cap=args.includes("--no-six-circle")?6:7;const f=endpointSlicer(m,C,g,absoluteQuartets([C])[0].bits,cap);console.log(JSON.stringify({m,C,orbit,edges:g.w,path,action,result:action==='split'?f.split(path):f.grade(path,limit)}));}
module.exports={endpointSlicer};
