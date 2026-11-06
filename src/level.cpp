#include "level.hpp"

namespace cxxlean {

Idx Levels::push(LevelNode n) {
  ex_.levels.push_back(n);
  return static_cast<Idx>(ex_.levels.size() - 1);
}

Idx Levels::succ(Idx l) { return push({LevelKind::Succ, l}); }
Idx Levels::max(Idx l, Idx r) { return push({LevelKind::Max, l, r}); }
Idx Levels::imax(Idx l, Idx r) { return push({LevelKind::IMax, l, r}); }

Idx Levels::instantiate(Idx l, const std::vector<Idx>& ps, const std::vector<Idx>& us) {
  const LevelNode n = ex_.levels[l];
  switch (n.kind) {
    case LevelKind::Zero: return l;
    case LevelKind::Param:
      for (size_t i = 0; i < ps.size(); ++i)
        if (ps[i] == n.a) return us[i];
      return l;  // not a parameter of this constant; checking it is not our job here
    case LevelKind::Succ: {
      Idx a = instantiate(n.a, ps, us);
      return a == n.a ? l : succ(a);
    }
    case LevelKind::Max:
    case LevelKind::IMax: {
      Idx a = instantiate(n.a, ps, us), b = instantiate(n.b, ps, us);
      if (a == n.a && b == n.b) return l;
      return push({n.kind, a, b});
    }
  }
  return l;
}

}  // namespace cxxlean
