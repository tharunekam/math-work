export function exhaustiveSmall() {
  let comparisons=0,suffixPaths=0,nonempty=0,graphs=0;
  for(let code=0;code<4096;code++){
    const rows=[0,0,0,0];let b=0;for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j&&((code>>b++)&1))rows[i]|=1<<j;
    graphs++;
    for(let p=0;p<4;p++)for(const [before,after] of [[1,1],[1,2],[2,1]]) {
      const prep=[];
      function prefixes(v,used,k){if(!k){prep.push([v,used]);return;}let r=rows[v]&~used;while(r){const n=31-Math.clz32(r);r^=1<<n;prefixes(n,used|1<<n,k-1);}}
      prefixes(p,1<<p,before);
      const terminal=prep.map(([v,used])=>{const hit=rows[v]&~used;if(after===1){suffixPaths++;return hit;}let endpoints=0;for(let w=0;w<4;w++)if(hit>>w&1){endpoints|=rows[w]&~(used|1<<w);suffixPaths++;}return endpoints;});
      let actual=0;
      function each(list) {
        if(list.length===before+after+1){actual|=1<<list.at(-1);return;}
        for(let x=0;x<4;x++)if(!list.includes(x)&&rows[list.at(-1)]>>x&1)each([...list,x]);
      }
      each([p]);
      for(let mask=0;mask<2**prep.length;mask++) {
        let endpoints=0;for(let i=0;i<terminal.length;i++)if(mask>>i&1)endpoints|=terminal[i];
        if(endpoints&~actual)throw Error('A guide invented a path');
        if(mask===2**prep.length-1 && endpoints!==actual)throw Error('Unrestricted guide lost a path');
        if(endpoints)nonempty++;
        for(let t=0;t<16;t++){if(((t^(t&~endpoints))&~actual)!==0)throw Error('False elimination');comparisons++;}
      }
    }
  }
  return {directedGraphs:graphs,targetedComparisons:comparisons,nonemptyGuides:nonempty,suffixPathCalls:suffixPaths};
}

console.log(JSON.stringify(exhaustiveSmall()));
