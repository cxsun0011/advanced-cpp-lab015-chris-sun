#include "project/graph.h"

#include <algorithm>
#include <limits>
#include <queue>
#include <stack>
#include <unordered_set>

Graph::Graph() = default;

bool Graph::empty() const noexcept {
    return adjacency_.empty();
}

std::size_t Graph::vertexCount() const noexcept {
    return adjacency_.size();
}

std::size_t Graph::edgeCount() const noexcept {
    std::size_t count = 0;
    for (const auto& [vertex, neighbors] : adjacency_) {
        count += neighbors.size();
    }
    return count;
}

bool Graph::addVertex(const Vertex& vertex) {
    return adjacency_.emplace(vertex, std::vector<Vertex>{}).second;
}

bool Graph::addEdge(const Vertex& from, const Vertex& to, int weight) {
    adjacency_.emplace(from, std::vector<Vertex>{});
    adjacency_.emplace(to, std::vector<Vertex>{});

    auto& adj = adjacency_.at(from);
    const auto key = std::make_pair(from, to);

    if (std::find(adj.begin(), adj.end(), to) != adj.end()) {
        weights_[key] = weight;
        return false;
    }

    adj.push_back(to);
    weights_[key] = weight;
    return true;
}

bool Graph::removeVertex(const Vertex& vertex) {
    const auto it = adjacency_.find(vertex);
    if (it == adjacency_.end()) {
        return false;
    }

    adjacency_.erase(it);

    for (auto& [_, adj] : adjacency_) {
        adj.erase(std::remove(adj.begin(), adj.end(), vertex), adj.end());
    }

    for (auto w_it = weights_.begin(); w_it != weights_.end(); ) {
        if (w_it->first.first == vertex || w_it->first.second == vertex) {
            w_it = weights_.erase(w_it);
        } else {
            ++w_it;
        }
    }

    return true;
}

bool Graph::removeEdge(const Vertex& from, const Vertex& to) {
    const auto it = adjacency_.find(from);
    if (it == adjacency_.end()) {
        return false;
    }

    auto& adj = it->second;
    const auto pos = std::find(adj.begin(), adj.end(), to);
    if (pos == adj.end()) {
        return false;
    }

    adj.erase(pos);
    weights_.erase(std::make_pair(from, to));
    return true;
}

bool Graph::containsVertex(const Vertex& vertex) const {
    return adjacency_.find(vertex) != adjacency_.end();
}

bool Graph::containsEdge(const Vertex& from, const Vertex& to) const {
    const auto it = adjacency_.find(from);
    if (it == adjacency_.end()) {
        return false;
    }
    const auto& adj = it->second;
    return std::find(adj.begin(), adj.end(), to) != adj.end();
}

std::vector<Graph::Vertex> Graph::neighbors(const Vertex& vertex) const {
    const auto it = adjacency_.find(vertex);
    if (it == adjacency_.end()) {
        throw std::out_of_range("Vertex not found: " + vertex);
    }
    return it->second;
}

int Graph::weight(const Vertex& from, const Vertex& to) const {
    const auto it = weights_.find(std::make_pair(from, to));
    if (it == weights_.end()) {
        throw std::out_of_range("Edge not found: " + from + " -> " + to);
    }
    return it->second;
}

std::vector<Graph::Vertex> Graph::vertices() const {
    std::vector<Vertex> result;
    result.reserve(adjacency_.size());
    for (const auto& [vertex, _] : adjacency_) {
        result.push_back(vertex);
    }
    std::sort(result.begin(), result.end());
    return result;
}

std::vector<std::pair<Graph::Vertex, Graph::Vertex>> Graph::edges() const {
    std::vector<std::pair<Vertex, Vertex>> result;
    result.reserve(edgeCount());
    for (const auto& [from, neighbors] : adjacency_) {
        for (const auto& to : neighbors) {
            result.emplace_back(from, to);
        }
    }
    std::sort(result.begin(), result.end());
    return result;
}

std::vector<Graph::Vertex> Graph::bfs(const Vertex& start) const {
    if (!containsVertex(start)) {
        throw std::out_of_range("Start vertex not found: " + start);
    }

    std::vector<Vertex> order;
    std::unordered_set<Vertex> visited;
    std::queue<Vertex> q;

    visited.insert(start);
    q.push(start);

    while (!q.empty()) {
        Vertex current = q.front();
        q.pop();
        order.push_back(current);

        for (const auto& next : adjacency_.at(current)) {
            if (visited.insert(next).second) {
                q.push(next);
            }
        }
    }

    return order;
}

std::vector<Graph::Vertex> Graph::dfs(const Vertex& start) const {
    if (!containsVertex(start)) {
        throw std::out_of_range("Start vertex not found: " + start);
    }

    std::vector<Vertex> order;
    std::unordered_set<Vertex> visited;
    std::stack<Vertex> s;

    s.push(start);

    while (!s.empty()) {
        Vertex current = s.top();
        s.pop();

        if (!visited.insert(current).second) {
            continue;
        }
        order.push_back(current);

        const auto& adj = adjacency_.at(current);
        for (auto it = adj.rbegin(); it != adj.rend(); ++it) {
            if (visited.find(*it) == visited.end()) {
                s.push(*it);
            }
        }
    }

    return order;
}

bool Graph::hasPath(const Vertex& from, const Vertex& to) const {
    if (!containsVertex(from) || !containsVertex(to)) {
        return false;
    }
    if (from == to) {
        return true;
    }

    std::unordered_set<Vertex> visited;
    std::queue<Vertex> q;

    visited.insert(from);
    q.push(from);

    while (!q.empty()) {
        Vertex current = q.front();
        q.pop();

        for (const auto& next : adjacency_.at(current)) {
            if (next == to) {
                return true;
            }
            if (visited.insert(next).second) {
                q.push(next);
            }
        }
    }

    return false;
}

std::vector<Graph::Vertex> Graph::shortestPath(const Vertex& from, const Vertex& to) const {
    if (!containsVertex(from) || !containsVertex(to)) {
        throw std::out_of_range("Vertex not found in shortestPath");
    }
    if (from == to) {
        return {from};
    }

    using State = std::pair<long long, Vertex>;
    std::priority_queue<State, std::vector<State>, std::greater<State>> pq;
    std::unordered_map<Vertex, long long> dist;
    std::unordered_map<Vertex, Vertex> parent;

    for (const auto& [v, _] : adjacency_) {
        dist[v] = std::numeric_limits<long long>::max();
    }

    dist[from] = 0;
    pq.emplace(0, from);

    while (!pq.empty()) {
        const auto [d, current] = pq.top();
        pq.pop();

        if (d > dist[current]) {
            continue;
        }
        if (current == to) {
            break;
        }

        for (const auto& next : adjacency_.at(current)) {
            const int w = weight(current, next);
            if (w < 0) {
                throw std::invalid_argument("Negative edge weights are not supported by shortestPath");
            }
            if (dist[current] != std::numeric_limits<long long>::max()) {
                const long long next_dist = dist[current] + static_cast<long long>(w);
                if (next_dist < dist[next]) {
                    dist[next] = next_dist;
                    parent[next] = current;
                    pq.emplace(next_dist, next);
                }
            }
        }
    }

    if (dist[to] == std::numeric_limits<long long>::max()) {
        return {};
    }

    std::vector<Vertex> path;
    for (Vertex at = to; ; at = parent.at(at)) {
        path.push_back(at);
        if (at == from) {
            break;
        }
    }
    std::reverse(path.begin(), path.end());
    return path;
}