undefined
const rows=reflectedQuad(banks(9,2),true);
if(rows.some(r=>r.possible||r.capped)||rows.length!==18) throw Error('incomplete');
console.log(JSON.stringify(rows,null,2));
