function packingReplay(){
 function* comp(n,q){if(q===1){yield [n];return}for(let i=0;i<=n;i++)for(let x of comp(n-i,q-1))yield [i,...x]}
 function key(a){return a.filter(v=>v>0).sort((x,y)=>y-x).join(",")}
 let checkedParents=0,checkedChildIncidences=0,profiles=0,packing=0,nonpacking=0,consecutiveObstructions=0,singletonObstructions=0,allEven=0;
 for(let r=3;r<=9;r++)for(let q=2;q<=6;q++){
 let actual=new Map;
 for(let beta of comp(r+1,q)){
 checkedParents++;let children=new Map;
 for(let j=0;j<q;j++)if(beta[j]){let c=beta.slice();c[j]--;let k=key(c);children.set(k,(children.get(k)||0)+1);checkedChildIncidences++}
 for(let [k,m] of children)actual.set(k,Math.max(m,actual.get(k)||0))
 }
 for(let [k,M] of actual){let a=k.split(",").map(Number);if(a.length===1)continue;profiles++;let m=new Map;for(let v of a)m.set(v,(m.get(v)||0)+1);let predicted=1;for(let v of m.keys())predicted=Math.max(predicted,1+(m.get(v+1)||0));if(a.length<q)predicted=Math.max(predicted,1+(m.get(1)||0));
 if(M!==predicted)throw Error("max multiplicity mismatch");
 let consecutive=[...m.keys()].some(v=>m.has(v+1)),singleton=a.length<q&&m.has(1);if(consecutive)consecutiveObstructions++;if(singleton)singletonObstructions++;
 if((M===1)!==(!consecutive&&!singleton))throw Error("packing iff");
 if(M===1)packing++;else nonpacking++;
 if(a.every(v=>v%2===0)){allEven++;if(M!==1)throw Error("even")}
 }
 }
 return {checkedParents,checkedChildIncidences,profiles,packing,nonpacking,consecutiveObstructions,singletonObstructions,allEven}
}
console.log(JSON.stringify(packingReplay(),null,2));
