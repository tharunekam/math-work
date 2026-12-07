'use strict';
function exact(source) {
 function unique(s,a,b){if(s.split(a).length!==2)throw Error('ambiguous enumerator hook '+a);return s.replace(a,b);}
 let s=source,slot=' const tn=Object.keys(old).find(';s=unique(s,slot,` const sk=Object.keys(old).find(k=>k.endsWith('/standard-enumeration.js'));if(!sk)throw Error('enumeration source');
 function one(v,a,b){if(v.split(a).length!==2)throw Error('unexpected normal DFS '+a);return v.replace(a,b);}
 let es=old[sk];es=one(es,'function enumerate(','function* enumerate(');es=one(es,'function dfs(i,id,set){visits++;','function* dfs(i,id,set){visits++;');es=one(es,'leaves++;onLeaf(f,set);return;','leaves++;onLeaf(f,set);yield undefined;return;');
 es=one(es,'dfs(i+1,to,set);','yield* dfs(i+1,to,set);');es=one(es,' dfs(0,0,(1<<lower)-1);',' yield* dfs(0,0,(1<<lower)-1);');old[sk]=es;
`+slot);
 s=unique(s,' function search(prices,planes,emit){',' function* search(prices,planes,emit){');
 s=unique(s,"stats.push(R.get('standard-enumeration').enumerate(","stats.push(yield* R.get('standard-enumeration').enumerate(");
 return s;
}
module.exports={exact};
