---
category: minorAnalysis
---
* Fixed a number of bugs where `Node.asIndirectExpr() = e` would hold for an expression `e` of glvalue category where it should have been `Node.asExpr() = e`. As a result, certain cases where `Node.asIndirectExpr()` was used may need to be rewritten to use `Node.asExpr()` instead. For example when the node is a stack-allocated array or a non-pointer qualifier of a member function call.