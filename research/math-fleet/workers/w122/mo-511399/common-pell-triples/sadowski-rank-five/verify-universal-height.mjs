function requireValue(ok,msg){if(!ok) throw Error(msg);}
const p=466830n,q=480260n;
requireValue(2n*27n*5n*7n*13n*19n===p && 4n*5n*11n*37n*59n===q &&2n*5n*17n*79n===q-p,'factorizations');
requireValue(p*q/25n%5n===2n,'quadratic nonresidue');
const low=q*(q-p)**2n,den=6n**6n*5n**4n;
requireValue(low**5n*25n**72n>den**5n*68n**72n,'24h > 14.4');
requireValue((64n*low)**25n*25n**792n>81n**25n*68n**792n,'24h > 31.68');
console.log(JSON.stringify({globalHeightLower:1.32,weakGlobalHeightLower:.6}));
