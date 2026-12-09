#include <charconv>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <sstream>
#include <algorithm>

using Row = std::vector<int>;
struct DatabaseRow {
    Row literals;
    Row reasons;
    bool active = false;
    bool derived = false;
    bool used = false;
};

void check(bool test, const std::string &why) {
    if (!test) throw std::runtime_error(why);
}

Row integers(const std::string &s, bool &deletion) {
    Row result;
    deletion = false;
    const char *cursor = s.data(), *end = cursor + s.size();
    while (cursor < end) {
        if (*cursor == ' ' || *cursor == '\r' || *cursor == '\t') { ++cursor; continue; }
        if (*cursor == 'd') { deletion = true; ++cursor; continue; }
        int value = 0;
        auto [next, error] = std::from_chars(cursor, end, value);
        check(error == std::errc() && next != cursor, "invalid integer");
        result.push_back(value);
        cursor = next;
    }
    return result;
}
void varint(std::ostream &out, std::uint64_t n) {
    while (n >= 128) { out.put(static_cast<char>((n & 127) | 128)); n >>= 7; }
    out.put(static_cast<char>(n));
}
int main(int argc, char **argv) {
    check(argc == 2, "supply file prefix");
    const std::string name(argv[1]);
    std::ifstream cnf(name + ".cnf"), proof(name + ".lrat");
    check(cnf.good() && proof.good(), "missing CNF or LRAT");
    std::string line, p, f;
    std::getline(cnf, line);
    std::istringstream header(line);
    int variables = 0, inputs = 0;
    header >> p >> f >> variables >> inputs;
    check(p == "p" && f == "cnf" && variables == 1925, "unexpected DIMACS header");
    std::vector<DatabaseRow> db(1);
    bool deletion = false;
    while (std::getline(cnf,line)) {
        if (line.empty()) continue;
        Row row = integers(line,deletion);
        check(!deletion && !row.empty() && row.back() == 0,"invalid DIMACS row");
        row.pop_back();
        for (int lit : row) check(lit && std::abs(lit) <= variables, "input variable");
        db.push_back({std::move(row),{},true,false,false});
    }
    check(static_cast<int>(db.size()) == inputs+1, "count mismatch");
    long long deleted=0, additions=0, nHints=0;
    int empty = 0;
    std::vector<int> stamp(variables+1), assignment(variables+1);
    while (std::getline(proof,line)) {
        if (line.empty()) continue;
        Row a=integers(line,deletion);
        check(a.size() >= 2 && a.back()==0,"malformed action");
        int id=a[0];
        if (deletion) {
            for (size_t j=1;j+1<a.size();++j) {
                int k=a[j];
                check(k>0 && k<static_cast<int>(db.size()) && db[k].active,"bad deletion");
                db[k].active=false;
                ++deleted;
            }
            continue;
        }
        check(id>=static_cast<int>(db.size()),"nonmonotone addition");
        auto zero=std::find(a.begin()+1,a.end(),0);
        check(zero+1<a.end(),"missing proof");
        Row lits(a.begin()+1,zero), reasons(zero+1,a.end()-1);
        bool conflict=false;
        auto mark=[&](int lit) {
            int v=std::abs(lit), s=lit>0?1:-1;
            check(v && v<=variables,"invalid literal");
            if(stamp[v]==id) { if(assignment[v]!=s) conflict=true; }
            else { stamp[v]=id; assignment[v]=s; }
        };
        for(int lit:lits) mark(-lit);
        for(int k:reasons) {
            check(k>0,"non-RUP (negative RAT hint)");
            check(k<static_cast<int>(db.size()) && db[k].active,"nonexistent or deleted reason");
            if(conflict) continue;
            bool satisfied=false;
            int open=0,last=0;
            for(int lit:db[k].literals) {
                int v=std::abs(lit);
                if(stamp[v]!=id) { ++open;last=lit; }
                else if((lit>0)==(assignment[v]>0)) { satisfied=true; break; }
            }
            if(satisfied) continue;
            if(open==0) conflict=true;
            else if(open==1) mark(last);
        }
        check(conflict,"failed unit refutation at "+std::to_string(id));
        db.resize(id+1);
        db[id]={std::move(lits),std::move(reasons),true,true,false};
        nHints+=db[id].reasons.size();++additions;
        if(db[id].literals.empty()) empty=id;
    }
    check(empty>inputs,"no verified empty clause");
    db[empty].used=true;
    for(int i=empty;i>inputs;--i) if(db[i].used) for(int k:db[i].reasons) db[k].used=true;
    std::ofstream clauses(name+".trim.clauses",std::ios::binary),hints(name+".trim.hints",std::ios::binary);
    std::vector<int> newId(db.size());
    int leaves=0, nodes=0, lits=0; long long hintCount=0;
    for(int i=1;i<=inputs;++i) {newId[i]=i; if(db[i].used) ++leaves;}
    for(int i=inputs+1;i<=empty;++i) if(db[i].used) {
        newId[i]=inputs+(++nodes);
        varint(clauses,db[i].literals.size());
        for(int lit:db[i].literals) varint(clauses,2*std::abs(lit)+(lit<0));
        lits+=db[i].literals.size();
        varint(hints,db[i].reasons.size());
        int prev=0;
        for(int k:db[i].reasons) {
            check(newId[k]>0,"missing trimmed reason");
            int delta=newId[k]-prev;
            varint(hints,2*std::abs(delta)+(delta<0));
            prev=newId[k];
        }
        hintCount+=db[i].reasons.size();
    }
    std::cout<<"{\"variables\":"<<variables<<",\"inputs\":"<<inputs<<",\"rup_additions\":"<<additions
        <<",\"deleted\":"<<deleted<<",\"checked_positive_hints\":"<<nHints<<",\"verified_empty_id\":"<<empty
        <<",\"trim_input_rows\":"<<leaves<<",\"trim_additions\":"<<nodes<<",\"trim_literals\":"<<lits
        <<",\"trim_hints\":"<<hintCount<<"}\n";
}
