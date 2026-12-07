import './verify-projection-580.mjs';
import {active,G,marks,req,requireThat as need} from '../verify-native-mark-projection.mjs';
const previous=active.map(group=>group.map(r=>r.id));
for(const row of req('native-clause-projection-25.json').retired){
 const [s,id]=row.key.split(':').map(Number);
 previous[s].push(id);
}
need(previous.flat().length===20265,'previous positive signed domain');
const scope='singleton-closure-1660/';
const current=req(scope+'projection-580.json').eligible_ids,packet=req(scope+'native-1701-positive-arrows.json');
const check=(G,marks,oldIds,ids,receipt,need)=>{
 const present=(tab,c)=>{
   const d=Math.floor(c/G.N),t=c%G.N,A=G.arms(d,t);
   return tab.some(([a,v])=>v===t&&A.includes(a));
 };
 let checked=0, arrows=0;
 const unique=new Set();
 for(const record of receipt.rows){
   const {root,support,carrier_ids,implied}=record,t=root%G.N,d=Math.floor(root/G.N),ax=G.arms(d,t);
   need(t>0&&ax.length===3&&Math.min(...ax)===d,'canonical long antecedent');
   need(marks[support].some(h=>ax.includes(h)||G.rep[t]===h),'mandatory native support');
   const candidates=ids[support].filter(id=>present(G.bank.get(support+':'+id),root));
   const earlier=oldIds[support].filter(id=>present(G.bank.get(support+':'+id),root));
   need(candidates.length>0&&JSON.stringify(candidates)===JSON.stringify(carrier_ids),'exhaustive signed carrier IDs');
   for(const v of implied){
     const key=root+','+v;need(!unique.has(key)&&root!==v,'distinct nontrivial entailment');unique.add(key);
     need(earlier.some(id=>!present(G.bank.get(support+':'+id),v)),'already universally implied in prior catalogue');
     for(const id of candidates){need(present(G.bank.get(support+':'+id),v),'missing true signed successor');checked++}
     arrows++;
   }
 }
 need(arrows===receipt.additional_arrows,'all new entailments');
 return {antecedents:receipt.rows.length,signed_arrows:arrows,positive_model_comparisons:checked};
};
const result=check(G,marks,previous,current,packet,need);
need(JSON.stringify(result)===JSON.stringify(packet.audit),'expected verification statistics');
console.log(JSON.stringify(result));
