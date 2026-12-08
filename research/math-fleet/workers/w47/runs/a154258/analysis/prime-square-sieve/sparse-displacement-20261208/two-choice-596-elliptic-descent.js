function make596Descent(cm,pock,collect){
 const pri=cm.primeList(24000),family=[[320,7],[1800,16],[6400,32],[15600,48]],poly=new Map(),menus=new Map();
 const edges=new Map();
 function options(n){
  const key=String(n);if(edges.has(key))return edges.get(key);
  const tried=new Set(),next=[];
  for(const [limit,h] of family){
   if(!menus.has(limit))menus.set(limit,cm.discriminants(limit,h));
   const fresh=menus.get(limit).filter(d=>!tried.has(d));for(const d of fresh)tried.add(d);
   let rows=collect(n,fresh,pri).filter(z=>z.prp&&(BigInt(z.q)-1n)**2n>4n*n);
   rows.sort((u,v)=>u.q.length-v.q.length||u.D-v.D);
   for(const row of rows){try{
     if(!poly.has(row.D))poly.set(row.D,cm.hilbertPoly(row.D));
     const link=cm.ellipticLink({...row,N:key},poly.get(row.D));if(link)next.push(link);
     if(next.length>=2)break;
    }catch(e){if(!String(e).includes("precision")&&!String(e).includes("separate class roots"))throw e;}
   }
   if(next.length)break;
  }
  edges.set(key,next);return next;
 }
 return {options,terminal(n){if(n.toString().length>57)return null;const d=pock.construct([String(n)],32000);if(!d.done.length)return null;pock.verifyPocklington(d);return d;}};
}
if(typeof module!=="undefined")module.exports={make596Descent};
